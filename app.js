/* Mon Hifz — récitation corrigée (style Tarteel) + suivi et révisions (style Tathbeet) */
const API = 'https://api.alquran.cloud/v1';
const AUDIO = g => `https://cdn.islamic.network/quran/audio/128/ar.alafasy/${g}.mp3`;
const $ = id => document.getElementById(id);
const SR = window.SpeechRecognition || window.webkitSpeechRecognition;
const isAndroid = /Android/i.test(navigator.userAgent);

/* ---------- Texte arabe : nettoyage pour comparer ---------- */
const MARKS = /[ؐ-ًؚ-ٰٟۖ-ۭـ]/g;
function norm(s) {
  return s.replace(MARKS, '')
    .replace(/[أإآٱ]/g, 'ا').replace(/ى/g, 'ي').replace(/ة/g, 'ه')
    .replace(/ؤ/g, 'و').replace(/ئ/g, 'ي').replace(/ء/g, '')
    .replace(/[^ء-ي\s]/g, ' ').replace(/\s+/g, ' ').trim();
}
function lev(a, b) {
  const m = a.length, n = b.length; let prev = Array.from({ length: n + 1 }, (_, j) => j);
  for (let i = 1; i <= m; i++) {
    const cur = [i];
    for (let j = 1; j <= n; j++) cur[j] = Math.min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (a[i - 1] === b[j - 1] ? 0 : 1));
    prev = cur;
  }
  return prev[n];
}
// Tolérant aux petites erreurs de la reconnaissance vocale, strict sur les petits mots
function same(a, b) {
  if (a === b) return true;
  const L = Math.max(a.length, b.length);
  if (L <= 2) return false;
  if (confusion(a, b)) return false; // lettre proche mais différente (ح/ه, ق/ك…) = faute
  const d = lev(a, b);
  // Différence d'orthographe seulement (ا و ي en plus ou en moins : الرحمان/الرحمن, ملك/مالك) = accepté
  const sq = x => x.replace(/[اوي]/g, '');
  if (sq(a) === sq(b) && d <= 2) return true;
  // Mots très longs : une petite erreur d'écoute tolérée, mais jamais sur la fin du mot (كم/هم…)
  if (L >= 9 && d === 1 && a.slice(-3) === b.slice(-3)) return true;
  return false;
}
// Pour les mots collés/séparés : presque identiques seulement
const near = (a, b) => a === b || (lev(a, b) <= 1 && !confusion(a, b));
// Lettres qu'on confond souvent en récitant (makharij proches)
const PAIRS = ['حه', 'حخ', 'عا', 'قك', 'صس', 'ضد', 'ضظ', 'طت', 'ظذ', 'ظز', 'ذز', 'ذد', 'ثس', 'ثت', 'غخ', 'غر', 'زس'];
const LETTRE = { 'ح': 'Ḥā (ح, fond de la gorge)', 'ه': 'Hā (ه, souffle léger)', 'خ': 'Khā (خ)', 'ع': '‘Ayn (ع)', 'ا': 'Alif / hamza (ا)',
  'ق': 'Qāf (ق, fond de la langue)', 'ك': 'Kāf (ك)', 'ص': 'Ṣād (ص, emphatique)', 'س': 'Sīn (س)', 'ض': 'Ḍād (ض, emphatique)',
  'د': 'Dāl (د)', 'ط': 'Ṭā (ط, emphatique)', 'ت': 'Tā (ت)', 'ظ': 'Ẓā (ظ, emphatique)', 'ذ': 'Dhāl (ذ, langue sur les dents)',
  'ز': 'Zāy (ز)', 'ث': 'Thā (ث, langue sur les dents)', 'غ': 'Ghayn (غ)', 'ر': 'Rā (ر)' };
function confusion(said, good) {
  if (said.length !== good.length) return null;
  const diff = [...good].map((c, i) => [said[i], c]).filter(([a, b]) => a !== b);
  if (diff.length !== 1) return null;
  const [a, b] = diff[0];
  return PAIRS.some(pr => pr.includes(a) && pr.includes(b)) ? [a, b] : null;
}
const MUQ = new Set(['الم', 'المص', 'الر', 'المر', 'كهيعص', 'طه', 'طسم', 'طس', 'يس', 'ص', 'حم', 'عسق', 'ق', 'ن']);
const PREFIXES = ['اعوذ بالله من الشيطان الرجيم', 'بسم الله الرحمن الرحيم'].map(p => p.split(' '));

/* ---------- État ---------- */
let surahs = [], words = [], ayahs = [], cur = null;
let pos = 0, rangeStart = 0, rangeEnd = 0, mode = 'hide';
let listening = false, rec = null, sessionStart = 0, pending = null, pendingTimer = null, lastToks = [];
let mistakes = 0, helps = 0, revealed = new Set(), errIdx = -1, justIdx = -1;
let playing = false, audioCtx = null;

/* ---------- Démarrage ---------- */
init();
async function init() {
  lucide.createIcons();
  document.querySelectorAll('.tabbtn').forEach(b => b.onclick = () => showTab(b.dataset.tab));
  document.querySelectorAll('.chip').forEach(b => b.onclick = () => {
    document.querySelectorAll('.chip').forEach(c => c.classList.remove('active'));
    b.classList.add('active'); mode = b.dataset.mode; save(); render();
  });
  $('surah').onchange = () => { const s = surahs[$('surah').value - 1]; $('from').value = 1; $('to').value = s.numberOfAyahs <= 10 ? s.numberOfAyahs : 5; loadSurah(); };
  $('from').onchange = $('to').onchange = () => { clampRange(); resetRange(); };
  $('btn-mic').onclick = toggleMic;
  $('btn-hint').onclick = hint;
  $('btn-listen').onclick = toggleListen;
  $('btn-restart').onclick = () => { stopAll(); resetRange(); };
  $('search').oninput = renderList;
  $('mushaf').onclick = e => {
    const el = e.target.closest('.w'); if (!el || listening || !el.classList.contains('done')) return;
    openSheet(+el.dataset.i);
  };
  if ('serviceWorker' in navigator) navigator.serviceWorker.register('sw.js').catch(() => {});

  if (!SR) status('⚠️ Ce navigateur ne sait pas écouter. Utilise Chrome (Android) ou Safari (iPhone).');

  try {
    surahs = JSON.parse(localStorage.getItem('surahs') || '[]');
    if (!surahs.length) {
      surahs = (await (await fetch(`${API}/surah`)).json()).data;
      localStorage.setItem('surahs', JSON.stringify(surahs));
    }
  } catch { $('mushaf').innerHTML = '<p class="loading">Pas de connexion internet. Réessaie plus tard.</p>'; return; }

  $('surah').innerHTML = surahs.map(s => `<option value="${s.number}">${s.number}. ${s.englishName} — ${s.name.replace('سُورَةُ ', '')}</option>`).join('');
  const st = JSON.parse(localStorage.getItem('last') || '{"surah":1,"from":1,"to":7,"mode":"hide"}');
  $('surah').value = st.surah; $('from').value = st.from; $('to').value = st.to; mode = st.mode || 'hide';
  document.querySelectorAll('.chip').forEach(c => c.classList.toggle('active', c.dataset.mode === mode));
  await loadSurah();
  renderHifz();
}
function save() { localStorage.setItem('last', JSON.stringify({ surah: +$('surah').value, from: +$('from').value, to: +$('to').value, mode })); }
function status(t) { $('status').textContent = t; }
function showTab(t) {
  document.querySelectorAll('.tab').forEach(x => x.classList.toggle('active', x.id === 'tab-' + t));
  document.querySelectorAll('.tabbtn').forEach(x => x.classList.toggle('active', x.dataset.tab === t));
  if (t === 'hifz') { stopAll(); renderHifz(); }
}

/* ---------- Chargement d'une sourate ---------- */
async function loadSurah() {
  stopAll();
  const n = +$('surah').value;
  $('mushaf').innerHTML = '<p class="loading">Chargement…</p>';
  try {
    const d = (await (await fetch(`${API}/surah/${n}/editions/quran-simple,quran-simple-clean,quran-tajweed`)).json()).data;
    cur = { n, nAyahs: d[0].ayahs.length };
    words = []; ayahs = [];
    d[0].ayahs.forEach((a, i) => {
      let disp = [];
      a.text.split(/\s+/).filter(Boolean).forEach(t => { // signes de pause (ۛ ۖ…) collés au mot d'avant
        if (!norm(t) && disp.length) disp[disp.length - 1] += ' ' + t; else if (norm(t)) disp.push(t);
      });
      let clean = norm(d[1].ayahs[i].text).split(' ');
      if (clean.length !== disp.length) clean = disp.map(norm);
      let taj = d[2] ? tajweedWords(d[2].ayahs[i].text) : [];
      if (i === 0 && n !== 1 && n !== 9 && clean.slice(0, 4).join(' ') === 'بسم الله الرحمن الرحيم') { disp = disp.slice(4); clean = clean.slice(4); if (taj.slice(0, 4).map(x => norm(x.plain)).join(' ') === 'بسم الله الرحمن الرحيم') taj = taj.slice(4); }
      taj = alignTaj(taj, clean) || []; // découpage impossible : texte simple sans couleurs
      const start = words.length;
      let u = 0;
      disp.forEach((t, k) => words.push({ up: (taj[k] && taj[k].plain === '') ? u : ++u, cs: taj[k] ? taj[k].cs : [...t].map(c => ({ c, k: '' })), t: taj[k] ? (taj[k].plain || '\u200b') : t, h: taj[k] ? taj[k].html : '', n: clean[k] || norm(t), ayah: a.numberInSurah, g: a.number, muq: (k === 0 && MUQ.has(clean[k]) && clean.length <= 2) }));
      ayahs.push({ num: a.numberInSurah, g: a.number, start, end: words.length });
    });
  } catch { $('mushaf').innerHTML = '<p class="loading">Impossible de charger la sourate (connexion ?).</p>'; return; }
  clampRange(); resetRange();
}
function clampRange() {
  if (!cur) return;
  let f = Math.max(1, Math.min(+$('from').value || 1, cur.nAyahs));
  let t = Math.max(f, Math.min(+$('to').value || f, cur.nAyahs));
  $('from').value = f; $('to').value = t; $('from').max = $('to').max = cur.nAyahs; save();
}
function resetRange() {
  if (!cur) return;
  const f = +$('from').value, t = +$('to').value;
  rangeStart = ayahs[f - 1].start; rangeEnd = ayahs[t - 1].end;
  pos = rangeStart; mistakes = 0; helps = 0; revealed = new Set(); errIdx = -1;
  hideFeedback(); render();
  status(SR ? 'Appuie sur le micro et récite. Je t\'arrête à la moindre faute.' : $('status').textContent);
}

/* ---------- Couleurs du tajwid (style mushaf Dar Al-Maarifa) ---------- */
// Codes du texte quran-tajweed : [code[lettres] ou [code:n[lettres]
// Légende du mushaf : ikhfa + ghunna = vert ; idgham + non prononcé = gris
const TAJ = { m: 'madd6', o: 'madd45', p: 'madd246', n: 'madd2', g: 'ghunna', f: 'ghunna', c: 'ghunna', i: 'ghunna',
  a: 'muet', w: 'muet', u: 'muet', d: 'muet', b: 'muet', q: 'qalqala', h: 'muet', l: 'muet', s: 'muet' };
const VOW = /[\u064B-\u0652\u06E1\u0670]/;
// Tafkhim du ر : fatha/damma, ou soukoun après fatha/damma (ou après hamzat wasl)
// Comme le mushaf : on colore seulement la lettre concernée, pas toute la règle
// [première partie (nun/mim/tanwin), dernière lettre]
const SPLIT = { f: ['ghunna', ''], c: ['ghunna', ''], i: ['ghunna', ''], w: ['', 'ghunna'], a: ['muet', 'ghunna'], u: ['muet', ''], d: ['muet', ''], b: ['muet', ''] };
function pushRule(chars, str, code) {
  const cs = [...str], isMark = c => /[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED\u0640]/.test(c);
  const bases = cs.map((c, i) => (!isMark(c) && !/\s/.test(c)) ? i : -1).filter(i => i >= 0);
  if (!SPLIT[code] || bases.length < 2) { // la voyelle avant la lettre appartient à la lettre d'avant : pas colorée
    cs.forEach((c, i) => chars.push({ c, k: bases.length && i < bases[0] ? '' : (TAJ[code] || '') })); return;
  }
  const [first, lastK] = SPLIT[code], L = bases[bases.length - 1], F = bases[0];
  const hasTanwin = cs.slice(0, L).some(c => /[\u064B-\u064D]/.test(c));
  cs.forEach((c, i) => {
    let k = '';
    if (i >= L) k = lastK;
    else if (hasTanwin) k = /[\u064B-\u064D]/.test(c) ? first : '';      // tanwin = le nun
    else if (i >= F && !/\s/.test(c)) k = first;                          // le nun / mim sakin
    chars.push({ c, k });
  });
}
function tafkhimRa(chars) {
  const isMark = c => /[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED\u0640]/.test(c);
  const vowelAt = i => { let v = ''; for (let j = i + 1; j < chars.length && isMark(chars[j].c); j++) if (VOW.test(chars[j].c)) v += chars[j].c; return v; };
  const kind = v => /[\u064E\u064F\u064B\u064C]/.test(v) ? 'lourd' : /[\u0650\u064D]/.test(v) ? 'leger' : 'sakin';
  const prevLetter = i => { for (let j = i - 1; j >= 0; j--) if (!isMark(chars[j].c) && !/\s/.test(chars[j].c)) return j; return -1; };
  chars.forEach((x, i) => {
    if (x.c !== 'ر' || x.k) return;
    let k = kind(vowelAt(i));
    if (k === 'sakin') {
      let j = prevLetter(i);
      while (j >= 0 && kind(vowelAt(j)) === 'sakin' && chars[j].c !== 'ٱ') j = prevLetter(j);
      k = j >= 0 && (chars[j].c === 'ٱ' || kind(vowelAt(j)) === 'lourd') ? 'lourd' : 'leger';
    }
    if (k === 'lourd') x.k = 'tafkhim';
  });
}
const esc = c => c.replace(/&/g, '&amp;').replace(/</g, '&lt;');
function tajweedWords(txt) {
  const chars = []; const re = /\[([a-z])(?::\d+)?\[([^\]]*)\]/g; let last = 0, m;
  const push = (str, k) => { for (const c of str) chars.push({ c, k: TAJ[k] || '' }); };
  while ((m = re.exec(txt))) { push(txt.slice(last, m.index), ''); pushRule(chars, m[2], m[1]); last = re.lastIndex; }
  push(txt.slice(last), '');
  tafkhimRa(chars);
  for (let i = 1; i < chars.length; i++) // chadda, voyelles… prennent la couleur de leur lettre
    if (!chars[i].k && chars[i - 1].k && /[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED]/.test(chars[i].c) && !/[\u064B-\u064D]/.test(chars[i - 1].c)) chars[i].k = chars[i - 1].k;
  const out = []; let cur = [];
  const flush = () => {
    if (!cur.length) return;
    const plain = cur.map(x => x.c).join('');
    if (!norm(plain) && out.length) { const o = out[out.length - 1]; o.plain += ' ' + plain; o.html += ' ' + toHtml(cur); o.cs.push({ c: ' ', k: '' }, ...cur); }
    else if (norm(plain)) out.push({ plain, html: toHtml(cur), cs: cur.slice() });
    cur = [];
  };
  for (const x of chars) { if (/\s/.test(x.c)) flush(); else cur.push(x); }
  flush();
  return out;
}
// Fait correspondre les mots du texte tajwid avec ceux du texte simple (ex. « يا أيها » = 1 mot en tajwid)
function alignTaj(taj, clean) {
  const res = []; let j = 0; const ok = (a, b) => lev(a, b) <= 2;
  for (let k = 0; k < clean.length; k++) {
    if (j >= taj.length) return null;
    const tn = norm(taj[j].plain).replace(/ /g, '');
    if (ok(tn, clean[k])) { res.push(taj[j++]); continue; }
    if (k + 1 < clean.length && ok(tn, clean[k] + clean[k + 1])) { res.push(taj[j++], { plain: '', html: '\u200b', cs: [] }); k++; continue; }
    return null;
  }
  return j === taj.length ? res : null;
}
function toHtml(cs) {
  let h = '', k = null, buf = '';
  const end = () => { if (buf) h += k ? `<span class="t-${k}">${esc(buf)}</span>` : esc(buf); buf = ''; };
  for (const x of cs) { if (x.k !== k) { end(); k = x.k; } buf += x.c; }
  end(); return h;
}

/* ---------- Mots entourés (comme au crayon dans le mushaf) ---------- */
const markKey = w => `${cur.n}:${w.ayah}:${w.up}`;
const getMarks = () => JSON.parse(localStorage.getItem('marques') || '{}');
const setMarks = m => localStorage.setItem('marques', JSON.stringify(m));
const getMark = w => getMarks()[markKey(w)];
const isMarkChar = c => /[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED]/.test(c);
// Lettres d'un mot : chaque lettre avec ses harakat
function clusters(cs) {
  const out = [];
  cs.forEach(x => { if (isMarkChar(x.c) && out.length && x.c !== ' ') out[out.length - 1].push(x); else out.push([x]); });
  return out;
}
function markedHtml(cs, L) {
  const cl = clusters(cs); let h = '', buf = [];
  const flush = () => { if (buf.length) h += toHtml(buf); buf = []; };
  cl.forEach((c, i) => {
    if (!L.includes(i)) { buf.push(...c); return; }
    flush();
    h += '<span class="lm">' + c.map(x => isMarkChar(x.c) ? `<span class="hm">${esc(x.c)}</span>` : (x.k ? `<span class="t-${x.k}">${esc(x.c)}</span>` : esc(x.c))).join('') + '</span>';
  });
  flush(); return h;
}
function addMark(w, auto) {
  const m = getMarks(), k = markKey(w), o = m[k] || { n: 0, L: [] };
  if (auto) o.n++;
  o.t = w.t; o.s = cur.n; o.a = w.ayah; o.d = today();
  m[k] = o; setMarks(m);
}
function removeMark(w) { const m = getMarks(); delete m[markKey(w)]; setMarks(m); }
function toggleLetter(w, i) {
  const m = getMarks(), k = markKey(w), o = m[k] || { n: 0, L: [], t: w.t, s: cur.n, a: w.ayah, d: today() };
  o.L = o.L.includes(i) ? o.L.filter(x => x !== i) : [...o.L, i];
  m[k] = o; setMarks(m);
}
// Son du mot seul (récitation mot par mot de quran.com)
const pad = n => String(n).padStart(3, '0');
let wordAudio = null;
function playWord(w) {
  if (wordAudio) wordAudio.pause();
  wordAudio = new Audio(`https://audio.qurancdn.com/wbw/${pad(cur.n)}_${pad(w.ayah)}_${pad(w.up)}.mp3`);
  wordAudio.play().catch(() => {});
}
// Toucher un mot visible : l'entourer, entourer une lettre, l'écouter
function openSheet(i) {
  const w = words[i], sheet = $('sheet');
  const draw = () => {
    const mk = getMark(w), L = (mk && mk.L) || [];
    const letters = clusters(w.cs).map((c, j) => c[0].c === ' ' ? '' :
      `<button class="lt ${L.includes(j) ? 'on' : ''}" data-j="${j}">${esc(c.map(x => x.c).join(''))}</button>`).join('');
    sheet.innerHTML = `<div class="sheet-in">
      <div class="sheet-word ar" dir="rtl">${wordHtml(i).replace(/class="w[^"]*"/, 'class="w done"')}</div>
      <p class="sheet-tip">Touche la lettre dont la haraka te pose problème :</p>
      <div class="letters" dir="rtl">${letters}</div>
      <div class="btns">
        <button data-a="listen" class="main">Écouter le mot</button>
        ${mk ? '<button data-a="off">Retirer la marque</button>' : '<button data-a="on">Entourer le mot</button>'}
        <button data-a="close">Fermer</button>
      </div>
      ${mk && mk.n ? `<p class="sheet-tip">Faute faite ${mk.n} fois sur ce mot.</p>` : ''}
    </div>`;
    sheet.querySelectorAll('.lt').forEach(b => b.onclick = () => { toggleLetter(w, +b.dataset.j); draw(); render(); });
    sheet.querySelectorAll('[data-a]').forEach(b => b.onclick = () => {
      const a = b.dataset.a;
      if (a === 'listen') playWord(w);
      if (a === 'on') addMark(w, false);
      if (a === 'off') removeMark(w);
      if (a === 'close') { sheet.className = 'sheet hidden'; return; }
      draw(); render();
    });
  };
  sheet.className = 'sheet'; draw();
}

/* ---------- Affichage du texte ---------- */
function render() {
  if (!cur) return;
  const f = +$('from').value, t = +$('to').value;
  let html = '';
  for (let a = f; a <= t; a++) {
    const A = ayahs[a - 1];
    for (let i = A.start; i < A.end; i++) html += wordHtml(i) + ' ';
    html += `<span class="num">﴿${toAr(A.num)}﴾</span> `;
  }
  $('mushaf').innerHTML = html;
  const c = $('mushaf').querySelector('.cur, .err');
  if (c) c.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
}
function wordHtml(i) {
  const w = words[i]; const cls = ['w'], mk = getMark(w);
  let inner = mk && w.cs.length ? markedHtml(w.cs, mk.L || []) : (w.h || w.t);
  if (mk) cls.push(mk.L && mk.L.length ? 'marked-l' : 'marked');
  if (i < pos || revealed.has(i) || mode === 'show') cls.push('done');
  else if (mode === 'hint') { const m = w.t.match(/^.[ً-ٰٟؐ-ؚۖ-ۭ]*/)[0]; inner = `${m}<span class="rest">${w.t.slice(m.length)}</span>`; cls.push('hint'); }
  else cls.push('hid');
  if (i === pos && listening) cls.push('cur');
  if (i === justIdx) cls.push('just');
  if (i === errIdx) cls.push('err');
  return `<span class="${cls.join(' ')}" data-i="${i}">${inner}</span>`;
}
const toAr = n => String(n).replace(/\d/g, d => '٠١٢٣٤٥٦٧٨٩'[d]);

/* ---------- Micro : écoute et correction ---------- */
function toggleMic() {
  if (!SR) return;
  if (listening) { stopMic(); status('En pause. Appuie sur le micro pour continuer.'); return; }
  if (pos >= rangeEnd) resetRange();
  stopListen(); hideFeedback(); errIdx = -1;
  if (!audioCtx) try { audioCtx = new (window.AudioContext || window.webkitAudioContext)(); } catch {}
  listening = true; $('btn-mic').classList.add('on');
  status('Je t\'écoute… récite.');
  startRec(); render();
}
function startRec() {
  rec = new SR();
  rec.lang = 'ar-SA'; rec.interimResults = true; rec.maxAlternatives = 1;
  rec.continuous = !isAndroid; // Android répète le texte en mode continu
  sessionStart = pos; pending = null;
  rec.onresult = e => {
    if (!listening) return;
    const toks = [];
    for (let j = 0; j < e.results.length; j++) {
      const r = e.results[j];
      norm(r[0].transcript).split(' ').filter(Boolean).forEach(w => toks.push({ w, final: r.isFinal }));
    }
    analyse(toks);
  };
  rec.onerror = e => {
    if (e.error === 'not-allowed' || e.error === 'service-not-allowed') { stopMic(); status('⚠️ Autorise le micro dans les réglages du navigateur.'); }
    else if (e.error === 'network') { stopMic(); status('⚠️ Il faut internet pour la reconnaissance de la voix.'); }
  };
  rec.onend = () => { if (listening) setTimeout(() => { if (listening) try { startRec(); } catch {} }, 150); };
  try { rec.start(); } catch {}
}
function stopMic() {
  listening = false; $('btn-mic').classList.remove('on');
  clearTimeout(pendingTimer);
  if (rec) { rec.onend = null; try { rec.abort(); } catch {} rec = null; }
  render();
}
function skipPrefix(toks) {
  let i = 0;
  for (const p of PREFIXES) {
    if (words[rangeStart] && same(words[rangeStart].n, p[0])) continue; // la sourate commence par ces mots (Al-Fatiha)
    let k = 0, j = i;
    while (k < p.length && j < toks.length && same(toks[j].w, p[k])) { k++; j++; }
    if (k >= 2) i = j;
  }
  return i;
}
function analyse(toks) {
  lastToks = toks;
  let i = 0, p = sessionStart;
  if (p === rangeStart) i = skipPrefix(toks);
  while (i < toks.length && p < rangeEnd) {
    const w = words[p], r = toks[i].w;
    if (w.muq) { // lettres isolées (الم, يس…) : on attend le mot suivant
      if (p + 1 >= rangeEnd) { p++; i = toks.length; break; }
      let k = i; while (k < toks.length && k < i + 6 && !same(toks[k].w, words[p + 1].n)) k++;
      if (k < toks.length && k < i + 6) { i = k; p++; continue; }
      break;
    }
    if (same(r, w.n)) { p++; i++; continue; }
    if (i + 1 < toks.length && near(r + toks[i + 1].w, w.n)) { p++; i += 2; continue; }
    if (p + 1 < rangeEnd && near(r, w.n + words[p + 1].n)) { p += 2; i++; continue; }
    if (p > rangeStart && same(r, words[p - 1].n)) { i++; continue; } // répéter le mot d'avant = autorisé
    // Mot différent
    if (toks[i].final) return fault(p, toks.slice(i).map(t => t.w));
    if (i === toks.length - 1) break; // mot en cours de prononciation
    if (pending && pending.p === p && pending.r === r) { if (Date.now() - pending.t > 900) return fault(p, toks.slice(i).map(t => t.w)); }
    else pending = { p, r, t: Date.now() };
    clearTimeout(pendingTimer); pendingTimer = setTimeout(() => listening && analyse(lastToks), 1000);
    break;
  }
  if (p !== pos) { justIdx = p - 1; pos = p; render(); }
  if (pos >= rangeEnd) finish();
}
// Comme une prof : dire QUELLE sorte de faute
function diagnose(p, rest) {
  const said = rest[0], w = words[p], N = words.length;
  if (rest.length > 1 && p + 1 < N && same(rest[0], words[p + 1].n) && same(rest[1], w.n))
    return { titre: 'Mots inversés', msg: 'Tu as <b>inversé l\'ordre de deux mots</b>.' };
  for (let k = 1; k <= 3; k++)
    if (p + k < N && same(said, words[p + k].n) && (rest.length < 2 || p + k + 1 >= N || same(rest[1], words[p + k + 1].n)))
      return { titre: 'Oubli', msg: `Tu as <b>oublié ${k === 1 ? 'un mot' : k + ' mots'}</b>.` };
  if (rest.length >= 2) { // est-ce un autre endroit de la sourate ?
    let best = -1;
    for (let q = 0; q < N - 1; q++) {
      if (q === p) continue;
      let m = 0; while (m < rest.length && m < 4 && q + m < N && same(rest[m], words[q + m].n)) m++;
      if (m >= Math.min(rest.length, 3) && m >= 2 && (best < 0 || Math.abs(q - p) < Math.abs(best - p))) best = q;
    }
    if (best >= 0) {
      const a = words[best].ayah;
      if (a === w.ayah) return { titre: 'Passage sauté', msg: best > p ? 'Tu as <b>sauté une partie du verset</b>.' : 'Tu es <b>revenue en arrière</b> dans le verset.' };
      return { titre: 'Mauvais verset', msg: `Tu es partie sur <b>le verset ${a}</b> au lieu du <b>verset ${w.ayah}</b>. Attention au mélange (moutachabihat).` };
    }
  }
  const c = confusion(said, w.n);
  if (c) return { titre: 'Prononciation', msg: `<b>Faute de lettre</b> : j'ai entendu <b>${LETTRE[c[0]] || c[0]}</b> au lieu de <b>${LETTRE[c[1]] || c[1]}</b>.` };
  return { titre: 'Mauvais mot', msg: `Tu as dit <span class="ar">« ${said} »</span> : <b>ce n'est pas le bon mot</b>.` };
}
function fault(p, rest, again) {
  pos = p; errIdx = p; stopMic();
  const w = words[p], d = diagnose(p, rest);
  if (!again) {
    mistakes++; beep(); if (navigator.vibrate) navigator.vibrate([120, 60, 120]);
    addMark(w, true);                       // le mot reste entouré pour les prochaines révisions
    setTimeout(() => playWord(w), 450);     // on entend le bon mot, comme la prof
  }
  const visible = mode === 'show' || revealed.has(p);
  showFeedback('err', `<b>Stop ! ${d.titre} — verset ${w.ayah}.</b><br>${d.msg}` +
    (visible ? `<br>Le bon mot : <span class="ar">« ${w.t} »</span>` : '<br>Écoute le bon mot, puis réessaie. Je l\'ai entouré pour tes prochaines révisions.'),
    [['Réessayer', 'main', retry], ['Voir le mot', '', () => { revealed.add(p); fault(p, rest, true); }], ['Réécouter le mot', '', () => playWord(w)], ['Écouter le verset', '', () => playAyahs(w.ayah, w.ayah)]]);
  status(`Fautes : ${mistakes}`);
  render();
}
function retry() { hideFeedback(); errIdx = -1; toggleMic(); }
function hint() {
  if (pos >= rangeEnd) return;
  revealed.add(pos); helps++; render();
  status('Indice : regarde le mot souligné, puis continue.');
}
function finish() {
  stopMic(); justIdx = -1; render();
  const f = +$('from').value, t = +$('to').value;
  const msg = mistakes === 0 && helps === 0 ? 'MachaAllah, aucune faute !' : `Fautes : ${mistakes} · Indices : ${helps}`;
  showFeedback('ok', `<b>Récitation terminée (versets ${f} à ${t}).</b><br>${msg}`,
    [['Recommencer', 'main', resetRange], ['Versets suivants', '', nextVerses]].filter(b => b[0] !== 'Versets suivants' || t < cur.nAyahs));
  recordSession(cur.n, f, t, mistakes + helps);
  status('Bravo, continue comme ça.');
}
function nextVerses() {
  const t = +$('to').value, len = t - +$('from').value + 1;
  $('from').value = t + 1; $('to').value = Math.min(cur.nAyahs, t + len); clampRange(); resetRange();
}
function showFeedback(kind, html, buttons) {
  const el = $('feedback'); el.className = 'feedback ' + kind;
  el.innerHTML = html + '<div class="btns"></div>';
  buttons.forEach(([label, cls, fn]) => { const b = document.createElement('button'); b.textContent = label; b.className = cls; b.onclick = fn; el.querySelector('.btns').appendChild(b); });
}
function hideFeedback() { $('feedback').className = 'feedback hidden'; }
function beep() {
  if (!audioCtx) return;
  const o = audioCtx.createOscillator(), g = audioCtx.createGain();
  o.frequency.value = 330; g.gain.value = 0.15; o.connect(g); g.connect(audioCtx.destination);
  o.start(); o.stop(audioCtx.currentTime + 0.25);
}

/* ---------- Écouter le récitateur (Mishary Alafasy) ---------- */
function toggleListen() {
  if (playing) { stopListen(); return; }
  const startAyah = pos < rangeEnd ? words[pos].ayah : +$('from').value;
  playAyahs(startAyah, +$('to').value);
}
async function playAyahs(a1, a2) {
  stopMic(); stopListen(); playing = true; $('btn-listen').classList.add('on');
  const times = +$('repeat').value, au = $('audio');
  for (let a = a1; a <= a2 && playing; a++) {
    for (let k = 0; k < times && playing; k++) {
      highlight(a); status(`Écoute du verset ${a}` + (times > 1 ? ` (${k + 1}/${times})` : ''));
      au.src = AUDIO(ayahs[a - 1].g);
      try { await au.play(); await new Promise(r => { au.onended = r; au.onpause = r; }); } catch { break; }
    }
  }
  stopListen();
}
function highlight(a) {
  document.querySelectorAll('.w.playing').forEach(x => x.classList.remove('playing'));
  const A = ayahs[a - 1];
  for (let i = A.start; i < A.end; i++) { const el = document.querySelector(`.w[data-i="${i}"]`); if (el) el.classList.add('playing'); }
  const el = document.querySelector(`.w[data-i="${A.start}"]`); if (el) el.scrollIntoView({ block: 'nearest', behavior: 'smooth' });
}
function stopListen() {
  if (!playing) return;
  playing = false; $('btn-listen').classList.remove('on');
  const au = $('audio'); au.onpause = null; au.pause();
  document.querySelectorAll('.w.playing').forEach(x => x.classList.remove('playing'));
  status('');
}
function stopAll() { stopMic(); stopListen(); }

/* ---------- Mon hifz : suivi + révisions (répétition espacée) ---------- */
const ymd = x => `${x.getFullYear()}-${String(x.getMonth() + 1).padStart(2, '0')}-${String(x.getDate()).padStart(2, '0')}`;
const today = () => ymd(new Date());
const addDays = (d, n) => { const x = new Date(d + 'T12:00:00'); x.setDate(x.getDate() + n); return ymd(x); };
function getH() { return JSON.parse(localStorage.getItem('hifz') || '{"s":{},"days":[]}'); }
function setH(h) { localStorage.setItem('hifz', JSON.stringify(h)); }
function recordSession(n, f, t, errors) {
  const h = getH(), s = h.s[n] || { status: 'learning', upTo: 0, interval: 0 };
  if (!h.days.includes(today())) h.days.push(today());
  s.last = today(); s.sessions = (s.sessions || 0) + 1;
  if (errors <= 1) s.upTo = Math.max(s.upTo || 0, t);
  const full = f === 1 && t === surahs[n - 1].numberOfAyahs;
  if (full || s.upTo >= surahs[n - 1].numberOfAyahs) {
    if (errors <= 1) { s.status = 'memorized'; s.interval = s.interval ? Math.min(s.interval * 2, 60) : 1; }
    else s.interval = 1;
    s.next = addDays(today(), s.interval);
  }
  h.s[n] = s; setH(h);
}
function streak(days) {
  const set = new Set(days); let d = set.has(today()) ? today() : addDays(today(), -1), c = 0;
  while (set.has(d)) { c++; d = addDays(d, -1); }
  return c;
}
function renderHifz() {
  const h = getH(), st = Object.entries(h.s);
  const mem = st.filter(([, s]) => s.status === 'memorized');
  const learn = st.filter(([, s]) => s.status === 'learning');
  const versets = mem.reduce((a, [n]) => a + surahs[n - 1].numberOfAyahs, 0) + learn.reduce((a, [, s]) => a + (s.upTo || 0), 0);
  const sk = streak(h.days);
  $('streak').innerHTML = sk ? `<i data-lucide="flame" style="width:18px;height:18px;vertical-align:-3px"></i> ${sk} j` : '';
  $('stats').innerHTML = `<div class="stat"><b>${mem.length}</b><span>sourates apprises</span></div><div class="stat"><b>${versets}</b><span>versets</span></div><div class="stat"><b>${sk}</b><span>jours d'affilée</span></div>`;

  const due = mem.filter(([, s]) => !s.next || s.next <= today()).map(([n]) => ({ n: +n, type: 'rev' }));
  const cont = learn.map(([n, s]) => ({ n: +n, type: 'learn', upTo: s.upTo || 0 })).filter(x => x.upTo < surahs[x.n - 1].numberOfAyahs);
  const items = [...due, ...cont];
  $('today').innerHTML = items.length ? '' : '<p class="empty">Rien à réviser aujourd\'hui. Marque les sourates que tu connais dans la liste ci-dessous, ou récite-en une nouvelle.</p>';
  items.forEach(x => {
    const s = surahs[x.n - 1], div = document.createElement('div'); div.className = 'todo';
    div.innerHTML = `<span><b>${s.englishName}</b><br><small>${x.type === 'rev' ? 'Révision de toute la sourate' : `Continuer : versets ${x.upTo + 1} à ${Math.min(s.numberOfAyahs, x.upTo + 5)}`}</small></span>`;
    const b = document.createElement('button'); b.textContent = x.type === 'rev' ? 'Réviser' : 'Apprendre';
    b.onclick = () => go(x.n, x.type === 'rev' ? 1 : x.upTo + 1, x.type === 'rev' ? s.numberOfAyahs : Math.min(s.numberOfAyahs, x.upTo + 5));
    div.appendChild(b); $('today').appendChild(div);
  });
  renderFaibles();
  renderList();
  lucide.createIcons();
}
function renderFaibles() {
  const m = Object.values(getMarks()).sort((x, y) => (y.n || 0) - (x.n || 0));
  const box = $('faibles'); box.innerHTML = '';
  if (!m.length) { box.innerHTML = '<p class="empty">Aucun mot entouré pour l\'instant. Les mots où tu te trompes viendront ici.</p>'; return; }
  m.slice(0, 30).forEach(o => {
    const d = document.createElement('div'); d.className = 'faible';
    d.innerHTML = `<span><span class="ar">${esc(o.t)}</span><small>${surahs[o.s - 1].englishName}, verset ${o.a}${o.n ? ` · ${o.n} faute${o.n > 1 ? 's' : ''}` : ''}</small></span>`;
    const b = document.createElement('button'); b.textContent = 'Réviser';
    b.onclick = () => go(o.s, o.a, o.a);
    d.appendChild(b); box.appendChild(d);
  });
}
function renderList() {
  const h = getH(), q = $('search').value.trim().toLowerCase();
  const LABEL = { undefined: 'À apprendre', learning: 'En cours', memorized: 'Apprise' };
  $('list').innerHTML = '';
  surahs.filter(s => !q || s.englishName.toLowerCase().includes(q) || s.name.includes(q) || String(s.number) === q).forEach(s => {
    const st = h.s[s.number]?.status, li = document.createElement('li');
    li.innerHTML = `<span class="n">${s.number}</span><span class="name">${s.englishName} <span class="ar">${s.name.replace('سُورَةُ ', '')}</span><small>${s.numberOfAyahs} versets${st === 'learning' && h.s[s.number].upTo ? ` · ${h.s[s.number].upTo} appris` : ''}</small></span>`;
    const b = document.createElement('button'); b.className = 'badge ' + (st || ''); b.textContent = LABEL[st];
    b.title = 'Toucher pour changer';
    b.onclick = () => { // À apprendre → En cours → Apprise → À apprendre
      const H = getH(), cs = H.s[s.number];
      if (!cs) H.s[s.number] = { status: 'learning', upTo: 0, interval: 0 };
      else if (cs.status === 'learning') Object.assign(cs, { status: 'memorized', upTo: s.numberOfAyahs, interval: 1, next: addDays(today(), 1) });
      else delete H.s[s.number];
      setH(H); renderHifz();
    };
    li.querySelector('.name').onclick = () => go(s.number, 1, s.numberOfAyahs <= 10 ? s.numberOfAyahs : 5);
    li.appendChild(b); $('list').appendChild(li);
  });
}
async function go(n, f, t) {
  $('surah').value = n; showTab('reciter');
  await loadSurah(); $('from').value = f; $('to').value = t; clampRange(); resetRange();
  window.scrollTo(0, 0);
}
