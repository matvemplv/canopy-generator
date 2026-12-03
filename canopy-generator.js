/* canopy-generator.js — НАВЕС·CAD
   Классический скрипт-загрузчик: ES-модули Three.js подтягиваются динамическим import()
   через importmap (CDN). Работает и по двойному клику (file://), и с сервера/хостинга. */

function showLoadError(message) {
  var l = document.getElementById('loader');
  if (l) { l.classList.remove('done'); l.classList.add('error'); }
  var m = document.getElementById('loaderMsg');
  if (m) m.innerHTML = message;
  var b = document.getElementById('loaderRetry');
  if (b) b.hidden = false;
}

(async () => {
  let THREE, OrbitControls;
  try {
    const mods = await Promise.all([
      import('three'),
      import('three/addons/controls/OrbitControls.js')
    ]);
    THREE = mods[0];
    OrbitControls = mods[1].OrbitControls;
  } catch (err) {
    console.error('[НАВЕС·CAD] module load failed:', err);
    showLoadError('Не удалось загрузить 3D-модули с CDN.<br>Проверьте интернет-соединение и повторите.');
    return;
  }
  main(THREE, OrbitControls);
})();

function main(THREE, OrbitControls) {

/* ═══════════════ constants & state ═══════════════ */
const $  = id => document.getElementById(id);
const $$ = sel => Array.from(document.querySelectorAll(sel));
const REDUCED = matchMedia('(prefers-reduced-motion: reduce)').matches;

const LIM = {
  postHeight: { min: 1.8, max: 6, step: 0.1 },
  postSpacing: { min: 1.2, max: 5, step: 0.1 },
  trussSpan: { min: 2, max: 16, step: 0.2 },
  trussCount: { min: 3, max: 50, step: 1 },
  postsPerSide: { min: 2, max: 12 }
};

const SEC = { post: 0.08, girder: 0.08, chord: 0.05, web: 0.03, purlinW: 0.04, purlinH: 0.02 };
const TRUSS_DEPTH = 0.25, OVERHANG = 0.15, PLATE = 0.18;
const WEIGHTS = { '0.08x0.08': 7.06, '0.05x0.05': 2.93, '0.03x0.03': 1.72, '0.04x0.02': 1.31 }; // кг/м
const SHAPE_NAMES = {
  arched: 'Арочная', 'semi-arched': 'Полуарочная', 'single-slope': 'Односкатная',
  'right-slope': 'Односкатная (правый треугольник)', gable: 'Двускатная'
};
const SHAPE_CODES = { arched: 'А', 'semi-arched': 'ПА', 'single-slope': 'ОС', 'right-slope': 'ПТ', gable: 'ДС' };
const MAT_NAMES = { polycarbonate: 'Сотовый поликарбонат', corrugated: 'Профнастил' };
const CORR = { amp: 0.016, period: 0.12 };

const DEFAULTS = {
  postHeight: 2.3, postsPerSide: 3, postSpacing: 2.5,
  trussShape: 'arched', trussSpan: 5.0, trussCount: 7,
  frameColor: '#374151', roofMaterial: 'polycarbonate', roofColor: '#78350F'
};
const state = { ...DEFAULTS };
const FRAME_LIST = $$('[data-frame]').map(b => ({ color: b.dataset.frame, ral: b.dataset.ral, name: b.dataset.name }));
const ROOF_LIST  = $$('[data-roof]').map(b => ({ color: b.dataset.roof, name: b.dataset.name }));

let renderer, scene, camera, controls, grid, sun;
let structure = null, dimsGroup = null;
let spec = null, rebuildPending = false, tween = null;
let showDims = true, showGrid = true;
const M = {}; // persistent materials

/* ═══════════════ geometry accumulator (fast merged frame) ═══════════════ */
const T_BOX = new THREE.BoxGeometry(1, 1, 1);
const T_CYL = new THREE.CylinderGeometry(0.5, 0.5, 1, 10);
const IDQ = new THREE.Quaternion();
const Z_AXIS = new THREE.Vector3(0, 0, 1);
const _v = new THREE.Vector3(), _q = new THREE.Quaternion(), _m = new THREE.Matrix4();
const _p = new THREE.Vector3(), _s = new THREE.Vector3(), _d = new THREE.Vector3();

class GeoBuilder {
  constructor() { this.p = []; this.n = []; this.i = []; this.o = 0; this.mass = 0; }
  _add(tpl, quat, sx, sy, sz, px, py, pz) {
    _m.compose(_p.set(px, py, pz), quat, _s.set(sx, sy, sz));
    const pa = tpl.attributes.position, na = tpl.attributes.normal, ia = tpl.index;
    for (let k = 0; k < pa.count; k++) {
      _v.fromBufferAttribute(pa, k).applyMatrix4(_m); this.p.push(_v.x, _v.y, _v.z);
      _v.fromBufferAttribute(na, k).applyQuaternion(quat); this.n.push(_v.x, _v.y, _v.z);
    }
    for (let k = 0; k < ia.count; k++) this.i.push(ia.getX(k) + this.o);
    this.o += pa.count;
  }
  box(px, py, pz, sx, sy, sz) { this._add(T_BOX, IDQ, sx, sy, sz, px, py, pz); }
  cyl(px, py, pz, d, h) { this._add(T_CYL, IDQ, d, h, d, px, py, pz); }
  member(ax, ay, az, bx, by, bz, w, h = w, ext = 0) {
    _d.set(bx - ax, by - ay, bz - az);
    const L = _d.length(); if (L < 1e-5) return;
    _q.setFromUnitVectors(Z_AXIS, _d.divideScalar(L));
    this._add(T_BOX, _q, w, h, L + ext, (ax + bx) / 2, (ay + by) / 2, (az + bz) / 2);
    this.mass += L * (WEIGHTS[w + 'x' + h] || 0);
  }
  build() {
    const g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.Float32BufferAttribute(this.p, 3));
    g.setAttribute('normal', new THREE.Float32BufferAttribute(this.n, 3));
    g.setIndex(this.i);
    return g;
  }
}

/* ═══════════════ truss profiles (strict engineering math) ═══════════════ */
function makeProfile(s) {
  const s2 = s.trussSpan / 2, base = s.postHeight + SEC.girder; // верх ригеля
  switch (s.trussShape) {
    case 'arched': {
      const rise = s.trussSpan * 0.14;
      const bot = x => base + rise * (1 - (x / s2) ** 2);
      return { curved: true, leftExtra: 0, rise, bottom: bot, top: x => bot(x) + TRUSS_DEPTH, slope: x => -2 * rise * x / (s2 * s2) };
    }
    case 'semi-arched': {
      const rl = s.trussSpan * 0.22, k = Math.PI / 2;
      const bot = x => {
        const t = (x + s2) / s.trussSpan;
        if (t < 0) return base + rl * (1 + k * (-t));
        if (t > 1) return base;
        return base + rl * (1 - Math.sin(t * k));
      };
      return {
        curved: true, leftExtra: rl, rise: rl, bottom: bot, top: x => bot(x) + TRUSS_DEPTH,
        slope: x => {
          const t = (x + s2) / s.trussSpan;
          if (t <= 0) return -rl * k / s.trussSpan;
          if (t >= 1) return 0;
          return -rl * k * Math.cos(t * k) / s.trussSpan;
        }
      };
    }
    case 'single-slope': { // параллельные наклонные пояса
      const m = Math.tan(10 * Math.PI / 180), rise = s.trussSpan * m;
      const bot = x => base + rise * (0.5 - x / s.trussSpan);
      return { curved: false, leftExtra: rise, rise, bottom: bot, top: x => bot(x) + TRUSS_DEPTH, slope: () => -m };
    }
    case 'right-slope': { // прямой треугольник: нижний пояс горизонтальный
      const m = Math.tan(10 * Math.PI / 180), rise = s.trussSpan * m;
      return {
        curved: false, leftExtra: rise, rise,
        bottom: () => base,
        top: x => base + rise * (0.5 - x / s.trussSpan),
        slope: () => -m
      };
    }
    case 'gable': {
      const m = Math.tan(18 * Math.PI / 180), heel = 0.12;
      return {
        curved: false, crease: true, leftExtra: 0, rise: s2 * m + heel,
        bottom: () => base, top: x => base + heel + (s2 - Math.abs(x)) * m,
        slope: x => x < 0 ? m : -m
      };
    }
  }
}

/* ═══════════════ frame construction ═══════════════ */
function buildTruss(b, s, prof, z) {
  const s2 = s.trussSpan / 2;
  const Mseg = prof.curved ? 36 : (prof.crease ? 2 : 1);
  const xs = []; for (let i = 0; i <= Mseg; i++) xs.push(-s2 + s.trussSpan * i / Mseg);
  for (let i = 0; i < Mseg; i++) {
    const a = xs[i], c = xs[i + 1];
    b.member(a, prof.bottom(a), z, c, prof.bottom(c), z, SEC.chord, SEC.chord, 0.045);
    b.member(a, prof.top(a), z, c, prof.top(c), z, SEC.chord, SEC.chord, 0.045);
  }
  for (const x of [-s2, s2]) b.member(x, prof.bottom(x), z, x, prof.top(x), z, SEC.chord, SEC.chord, 0.02);

  if (s.trussShape === 'gable') {
    b.member(0, prof.bottom(0), z, 0, prof.top(0), z, SEC.web, SEC.web, 0.03); // king-post
    for (const q of [-s2 / 2, s2 / 2]) {
      b.member(q, prof.bottom(q), z, q, prof.top(q), z, SEC.web, SEC.web, 0.03);
      b.member(0, prof.bottom(0), z, q, prof.top(q), z, SEC.web, SEC.web, 0.03);
    }
  } else {
    const N = Math.max(4, Math.min(18, Math.round(s.trussSpan / 0.55)));
    const withVert = s.trussShape !== 'single-slope';
    if (withVert) for (let i = 1; i < N; i++) {
      const x = -s2 + s.trussSpan * i / N;
      b.member(x, prof.bottom(x), z, x, prof.top(x), z, SEC.web, SEC.web, 0.03);
    }
    for (let i = 0; i < N; i++) { // zigzag \/\/\/
      const xa = -s2 + s.trussSpan * i / N, xb = -s2 + s.trussSpan * (i + 1) / N;
      if (i % 2 === 0) b.member(xa, prof.bottom(xa), z, xb, prof.top(xb), z, SEC.web, SEC.web, 0.03);
      else b.member(xa, prof.top(xa), z, xb, prof.bottom(xb), z, SEC.web, SEC.web, 0.03);
    }
  }
}

function buildFrame(s, prof, len) {
  const b = new GeoBuilder();
  const gx = s.trussSpan / 2 - 0.15;
  const z0 = -(s.postsPerSide - 1) * s.postSpacing / 2;
  for (const side of [-1, 1]) {
    const top = side < 0 ? s.postHeight + prof.leftExtra : s.postHeight;
    for (let j = 0; j < s.postsPerSide; j++) {
      const z = z0 + j * s.postSpacing;
      b.box(side * gx, top / 2, z, SEC.post, top, SEC.post); b.mass += top * WEIGHTS['0.08x0.08'];
      b.box(side * gx, 0.011, z, PLATE, 0.012, PLATE); b.mass += 3.05; // mounting plate at Y≈0
      for (const dx of [-0.065, 0.065]) for (const dz of [-0.065, 0.065])
        b.cyl(side * gx + dx, 0.030, z + dz, 0.018, 0.026); // anchor bolts
    }
    b.box(side * gx, top + 0.04, 0, SEC.girder, SEC.girder, len); b.mass += len * WEIGHTS['0.08x0.08'];
  }
  const step = len / (s.trussCount - 1);
  for (let i = 0; i < s.trussCount; i++) buildTruss(b, s, prof, -len / 2 + i * step);
  const pn = Math.max(2, Math.round(s.trussSpan / 0.6) + 1), ps = s.trussSpan / (pn - 1);
  for (let i = 0; i < pn; i++) { // purlins / обрешётка
    const x = -s.trussSpan / 2 + i * ps;
    b.box(x, prof.top(x) + SEC.chord / 2 + SEC.purlinH / 2, 0, SEC.purlinW, SEC.purlinH, len);
    b.mass += len * WEIGHTS['0.04x0.02'];
  }
  return b;
}

/* ═══════════════ roof sheet geometry ═══════════════ */
function buildRoofGeometry(s, prof, len, corr) {
  const w = s.trussSpan + 2 * OVERHANG, x0 = -w / 2;
  let xs = [];
  if (prof.curved) { const N = corr ? 32 : 96; for (let i = 0; i <= N; i++) xs.push({ x: x0 + w * i / N }); }
  else if (prof.crease) xs = [{ x: x0, sl: prof.slope(-1) }, { x: 0, sl: prof.slope(-1) }, { x: 0, sl: prof.slope(1) }, { x: w / 2, sl: prof.slope(1) }];
  else xs = [{ x: x0 }, { x: w / 2 }];

  const amp = corr ? CORR.amp : 0, lift = corr ? 0.045 + CORR.amp + 0.002 : 0.05;
  const nz = corr ? Math.min(2200, Math.max(40, Math.round(len / (CORR.period / 8)))) : 6;
  const pos = [], nor = [], uv = [], idx = [], row = xs.length;
  for (let iz = 0; iz <= nz; iz++) {
    const z = -len / 2 + len * iz / nz;
    const ph = z * 2 * Math.PI / CORR.period;
    const wave = amp * Math.sin(ph), dwave = amp * (2 * Math.PI / CORR.period) * Math.cos(ph);
    for (let ix = 0; ix < row; ix++) {
      const x = xs[ix].x, d = xs[ix].sl !== undefined ? xs[ix].sl : prof.slope(x);
      const inv = 1 / Math.hypot(1, d), nx = -d * inv, ny = inv;
      pos.push(x + wave * nx, prof.top(x) + lift + wave * ny, z);
      const nl = 1 / Math.hypot(d, 1, dwave * ny);
      nor.push(-d * nl, nl, -dwave * ny * nl);
      uv.push(corr ? (x - x0) : (x - x0) / 0.016, corr ? z : z / 0.5);
    }
  }
  for (let iz = 0; iz < nz; iz++) for (let ix = 0; ix < row - 1; ix++) {
    const a = iz * row + ix, c = a + row;
    idx.push(a, c, a + 1, a + 1, c, c + 1);
  }
  const g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));
  g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3));
  g.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));
  g.setIndex(idx);
  return g;
}

/* ═══════════════ dimensions (CAD annotations) ═══════════════ */
function roundRect(g, x, y, w, h, r) {
  if (g.roundRect) { g.beginPath(); g.roundRect(x, y, w, h, r); return; }
  g.beginPath(); g.moveTo(x + r, y); g.arcTo(x + w, y, x + w, y + h, r); g.arcTo(x + w, y + h, x, y + h, r);
  g.arcTo(x, y + h, x, y, r); g.arcTo(x, y, x + w, y, r); g.closePath();
}
function makeLabel(text) {
  const fs = 46, pad = 22, c = document.createElement('canvas'), g = c.getContext('2d');
  g.font = `700 ${fs}px "JetBrains Mono", monospace`;
  const tw = Math.ceil(g.measureText(text).width);
  c.width = tw + pad * 2 + 16; c.height = Math.round(fs + pad * 1.35);
  g.font = `700 ${fs}px "JetBrains Mono", monospace`;
  roundRect(g, 2, 2, c.width - 4, c.height - 4, 18);
  g.fillStyle = 'rgba(15,23,42,0.94)'; g.fill();
  g.lineWidth = 3.5; g.strokeStyle = '#EA580C'; g.stroke();
  g.fillStyle = '#EA580C'; g.fillRect(pad - 6, c.height / 2 - 11, 7, 22);
  g.fillStyle = '#F8FAFC'; g.textBaseline = 'middle';
  g.fillText(text, pad + 14, c.height / 2 + 2);
  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; t.anisotropy = 4;
  const m = new THREE.SpriteMaterial({ map: t, transparent: true, depthTest: false });
  m.userData.transient = true;
  const sp = new THREE.Sprite(m);
  const h = 0.30; sp.scale.set(h * c.width / c.height, h, 1); sp.renderOrder = 30;
  return sp;
}
function buildDims(sp) {
  const g = new THREE.Group();
  const w = sp.w, l = sp.len, H = sp.maxY;
  const zf = l / 2 + 0.6, xr = w / 2 + 0.6, hx = -w / 2 - 0.55, hz = l / 2 + 0.55;
  const line = (pts, mat) => {
    const geo = new THREE.BufferGeometry().setFromPoints(pts.map(p => new THREE.Vector3(...p)));
    g.add(new THREE.Line(geo, mat));
  };
  const cone = new THREE.ConeGeometry(0.045, 0.16, 10);
  const Y = new THREE.Vector3(0, 1, 0);
  const arrow = (end, dir) => {
    const mesh = new THREE.Mesh(cone, M.arrow);
    const d = new THREE.Vector3(...dir).normalize();
    mesh.quaternion.setFromUnitVectors(Y, d);
    mesh.position.set(end[0] - d.x * 0.08, end[1] - d.y * 0.08, end[2] - d.z * 0.08);
    g.add(mesh);
  };
  // ширина (X)
  line([[-w / 2, 0.02, l / 2 + 0.08], [-w / 2, 0.02, zf + 0.12]], M.ext);
  line([[w / 2, 0.02, l / 2 + 0.08], [w / 2, 0.02, zf + 0.12]], M.ext);
  line([[-w / 2, 0.02, zf], [w / 2, 0.02, zf]], M.dim);
  arrow([-w / 2, 0.02, zf], [-1, 0, 0]); arrow([w / 2, 0.02, zf], [1, 0, 0]);
  const lw = makeLabel(`Ш ${w.toFixed(2)} м`); lw.position.set(0, 0.35, zf); g.add(lw);
  // длина (Z)
  line([[w / 2 + 0.08, 0.02, -l / 2], [xr + 0.12, 0.02, -l / 2]], M.ext);
  line([[w / 2 + 0.08, 0.02, l / 2], [xr + 0.12, 0.02, l / 2]], M.ext);
  line([[xr, 0.02, -l / 2], [xr, 0.02, l / 2]], M.dim);
  arrow([xr, 0.02, -l / 2], [0, 0, -1]); arrow([xr, 0.02, l / 2], [0, 0, 1]);
  const ll = makeLabel(`Д ${l.toFixed(2)} м`); ll.position.set(xr, 0.35, 0); g.add(ll);
  // высота (Y)
  line([[hx - 0.15, 0.02, hz], [hx + 0.15, 0.02, hz]], M.ext);
  line([[hx - 0.15, H, hz], [hx + 0.15, H, hz]], M.ext);
  line([[hx, 0.02, hz], [hx, H, hz]], M.dim);
  arrow([hx, 0.02, hz], [0, -1, 0]); arrow([hx, H, hz], [0, 1, 0]);
  const lh = makeLabel(`В ${H.toFixed(2)} м`); lh.position.set(hx - 0.5, H / 2, hz); g.add(lh);
  return g;
}

/* ═══════════════ specification ═══════════════ */
function computeSpec(prof, len, mass) {
  const w = state.trussSpan + 2 * OVERHANG;
  const spacing = len / (state.trussCount - 1);
  let arc = 0, maxTop = 0, prev = null;
  for (let i = 0; i <= 240; i++) {
    const x = -w / 2 + w * i / 240, y = prof.top(x);
    if (prev) arc += Math.hypot(x - prev.x, y - prev.y);
    prev = { x, y }; if (y > maxTop) maxTop = y;
  }
  const corr = state.roofMaterial === 'corrugated';
  const maxY = maxTop + (corr ? 0.047 + 2 * CORR.amp : 0.05);
  const purlinCount = Math.max(2, Math.round(state.trussSpan / 0.6) + 1);
  return {
    len, w, spacing, maxY, mass,
    area: arc * len,
    purlinCount, purlinStep: state.trussSpan / (purlinCount - 1),
    posts: state.postsPerSide * 2,
    rise: prof.rise, leftExtra: prof.leftExtra,
    ok: spacing <= 1.15,
    need: Math.min(LIM.trussCount.max, Math.ceil(len / 1.15) + 1),
    article: `НВ-${SHAPE_CODES[state.trussShape]}-${state.trussSpan.toFixed(1)}×${len.toFixed(1)}-Ф${state.trussCount}`
  };
}

/* ═══════════════ rebuild & disposal ═══════════════ */
function disposeObject(root) {
  root.traverse(o => {
    if (o.geometry) o.geometry.dispose();
    const mats = Array.isArray(o.material) ? o.material : (o.material ? [o.material] : []);
    for (const mm of mats) if (mm.userData && mm.userData.transient) { if (mm.map) mm.map.dispose(); mm.dispose(); }
  });
}
function rebuild() {
  rebuildPending = false;
  if (structure) { scene.remove(structure); disposeObject(structure); structure = null; dimsGroup = null; }
  const len = (state.postsPerSide - 1) * state.postSpacing + 0.4;
  const prof = makeProfile(state);
  const corr = state.roofMaterial === 'corrugated';

  // dynamic sun / shadow frustum for the current footprint
  const bound = Math.max(len, state.trussSpan + 3) / 2 + 6;
  const sc = sun.shadow.camera;
  sc.left = -bound; sc.right = bound; sc.top = bound; sc.bottom = -bound; sc.far = bound * 4 + 40;
  sc.updateProjectionMatrix();
  sun.position.set(bound * 0.85, bound * 1.15 + 8, bound * 0.55);

  structure = new THREE.Group();
  const fb = buildFrame(state, prof, len);
  const frame = new THREE.Mesh(fb.build(), M.frame);
  frame.castShadow = true; frame.receiveShadow = true;
  structure.add(frame);

  const roof = new THREE.Mesh(buildRoofGeometry(state, prof, len, corr), corr ? M.roofCorr : M.roofPoly);
  roof.castShadow = corr; roof.receiveShadow = false;
  if (!corr) roof.renderOrder = 10;
  structure.add(roof);

  const pad = new THREE.Mesh(new THREE.BoxGeometry(state.trussSpan + 0.9, 0.04, len + 0.6), M.pad);
  pad.position.y = -0.015; pad.receiveShadow = true;
  structure.add(pad);

  spec = computeSpec(prof, len, fb.mass);
  dimsGroup = buildDims(spec);
  dimsGroup.visible = showDims;
  structure.add(dimsGroup);

  scene.add(structure);
  renderer.shadowMap.needsUpdate = true;
  updateSpecs();
}
function requestRebuild() {
  if (rebuildPending) return;
  rebuildPending = true;
  requestAnimationFrame(rebuild);
}

/* ═══════════════ DOM / specs rendering ═══════════════ */
function setVal(el, txt) {
  if (el.textContent !== txt) {
    el.textContent = txt;
    el.classList.remove('flash'); void el.offsetWidth; el.classList.add('flash');
  }
}
function setNum(id, v) {
  const el = $(id);
  if (document.activeElement !== el && el.value !== String(v)) el.value = v;
}
function shapeInfoText() {
  const L = state.trussSpan;
  switch (state.trussShape) {
    case 'arched': return `Подъём арки 0.14·L = ${(L * 0.14).toFixed(2)} м · высота фермы 0.25 м`;
    case 'semi-arched': return `Подъём слева 0.22·L = ${(L * 0.22).toFixed(2)} м · левые столбы удлинены автоматически`;
    case 'single-slope': return `Уклон 10° · перепад высот ${(L * Math.tan(10 * Math.PI / 180)).toFixed(2)} м · левые столбы удлинены`;
    case 'right-slope': return `Прямой треугольник · уклон 10° · перепад ${(L * Math.tan(10 * Math.PI / 180)).toFixed(2)} м · нижний пояс горизонтальный · левые столбы удлинены`;
    case 'gable': return `Уклон 18° · конёк +${(L / 2 * Math.tan(18 * Math.PI / 180) + 0.12).toFixed(2)} м над опорой`;
  }
}
function updateSpecs() {
  const sp = spec;
  setNum('postHeightNum', state.postHeight);
  setNum('postSpacingNum', state.postSpacing);
  setNum('trussSpanNum', state.trussSpan);
  setNum('trussCountNum', state.trussCount);
  setVal($('postsPerSideVal'), String(state.postsPerSide));
  $('btnPostsMinus').disabled = state.postsPerSide <= LIM.postsPerSide.min;
  $('btnPostsPlus').disabled = state.postsPerSide >= LIM.postsPerSide.max;
  setVal($('postsTotal'), `Всего: ${sp.posts} ${sp.posts === 4 ? 'столба' : 'столбов'}`);
  setVal($('girderLengthVal'), sp.len.toFixed(2) + ' м');
  setVal($('shapeInfo'), shapeInfoText());
  setVal($('articleCode'), sp.article);

  $$('.preset').forEach(b => {
    const w = parseFloat(b.dataset.w), l = parseFloat(b.dataset.l);
    b.classList.toggle('active', Math.abs(state.trussSpan - w) < 0.01 && Math.abs(sp.len - l) < 0.51);
  });

  const cls = sp.ok ? 'ok' : 'warn';
  const sv = $('trussSpacingVal');
  setVal(sv, sp.spacing.toFixed(2) + ' м');
  $('spacingMetric').className = 'metric ' + cls;
  setVal($('trussSpacingNote'), sp.ok ? 'Норма снеговой нагрузки' : `Рекомендуется увеличить кол-во ферм · оптимально ≥ ${sp.need} шт`);

  setVal($('specLen'), sp.len.toFixed(2) + ' м');
  setVal($('specWidth'), sp.w.toFixed(2) + ' м');
  setVal($('specHeight'), sp.maxY.toFixed(2) + ' м');
  setVal($('specArea'), sp.area.toFixed(1) + ' м²');
  const ss = $('specSpacing');
  setVal(ss, sp.spacing.toFixed(2) + ' м');
  ss.className = cls;
  setVal($('specPurlin'), sp.purlinStep.toFixed(2) + ' м');
  setVal($('specPosts'), sp.posts + ' шт');
  setVal($('specMass'), '≈ ' + Math.round(sp.mass) + ' кг');
  $('loadBadge').className = 'badge ' + cls;
  setVal($('loadBadgeText'), sp.ok ? 'Норма снеговой нагрузки' : 'Рекомендуется увеличить кол-во ферм');
}
function setFill(input) {
  const pct = (input.value - input.min) / (input.max - input.min) * 100;
  input.style.setProperty('--fill', pct + '%');
}
function syncSelections() {
  $$('.shape-card').forEach(b => {
    const on = b.dataset.shape === state.trussShape;
    b.classList.toggle('active', on); b.setAttribute('aria-pressed', on);
  });
  $$('.mat-card').forEach(b => {
    const on = b.dataset.roofmat === state.roofMaterial;
    b.classList.toggle('active', on); b.setAttribute('aria-pressed', on);
  });
  $$('[data-frame]').forEach(b => {
    const on = b.dataset.frame === state.frameColor;
    b.classList.toggle('active', on); b.setAttribute('aria-pressed', on);
  });
  $$('[data-roof]').forEach(b => {
    const on = b.dataset.roof === state.roofColor;
    b.classList.toggle('active', on); b.setAttribute('aria-pressed', on);
  });
}
function syncUI(schedule = true) {
  $('postHeight').value = state.postHeight;
  $('postSpacing').value = state.postSpacing;
  $('trussSpan').value = state.trussSpan;
  $('trussCount').value = state.trussCount;
  ['postHeight', 'postSpacing', 'trussSpan', 'trussCount'].forEach(id => setFill($(id)));
  syncSelections();
  if (schedule) requestRebuild();
}

/* ═══════════════ size presets ═══════════════ */
function applyPreset(w, l) {
  state.trussSpan = Math.min(LIM.trussSpan.max, Math.max(LIM.trussSpan.min, Math.round(w / 0.2) * 0.2));
  let best = null;
  for (let n = LIM.postsPerSide.min; n <= LIM.postsPerSide.max; n++) {
    const sp = (l - 0.4) / (n - 1);
    if (sp >= LIM.postSpacing.min && sp <= LIM.postSpacing.max) {
      const d = Math.abs(sp - 2.5);
      if (!best || d < best.d) best = { n, sp: Math.round(sp * 10) / 10, d };
    }
  }
  if (!best) { toast('Не удалось подобрать шаг столбов для этого размера', 'warn'); return; }
  state.postsPerSide = best.n;
  state.postSpacing = best.sp;
  syncUI();
  toast(`Типовой габарит ${w}×${l} м применён`);
}

/* ═══════════════ export ═══════════════ */
function buildExportText() {
  const s = state, sp = spec;
  const frame = FRAME_LIST.find(f => f.color === s.frameColor) || FRAME_LIST[0];
  const roof = ROOF_LIST.find(r => r.color === s.roofColor) || ROOF_LIST[0];
  const D = '═'.repeat(48), L = '─'.repeat(48);
  const status = sp.ok ? 'НОРМА СНЕГОВОЙ НАГРУЗКИ' : 'ВНИМАНИЕ: УВЕЛИЧИТЬ КОЛ-ВО ФЕРМ';
  return [
    D,
    '  ТЕХНИЧЕСКОЕ ЗАДАНИЕ · МЕТАЛЛИЧЕСКИЙ НАВЕС',
    '  Конфигуратор НАВЕС·CAD · ' + sp.article,
    '  Дата: ' + new Date().toLocaleDateString('ru-RU'),
    L,
    '1. ОПОРНЫЕ СТОЛБЫ',
    '   • Длина столба от пола: ' + s.postHeight.toFixed(1) + ' м',
    '   • Столбов на сторону: ' + s.postsPerSide + ' шт (всего ' + sp.posts + ')',
    '   • Шаг между столбами: ' + s.postSpacing.toFixed(1) + ' м',
    '   • Сечение: труба 80×80 мм, пластина 180×180×12 мм',
    '2. РИГЕЛИ',
    '   • Длина ригеля: ' + sp.len.toFixed(2) + ' м ((N−1)×шаг + 0.4 м)',
    '   • Свесы: по 0.20 м спереди и сзади',
    '   • Оси: X = ±(пролёт/2 − 0.15) м · труба 80×80 мм',
    '3. ФЕРМЫ',
    '   • Форма: ' + SHAPE_NAMES[s.trussShape],
    '   • Пролёт фермы: ' + s.trussSpan.toFixed(1) + ' м',
    '   • Количество ферм: ' + s.trussCount + ' шт',
    '   • Шаг ферм: ' + sp.spacing.toFixed(2) + ' м — ' + status,
    '   • Строительная высота 0.25 м · подъём: ' + sp.rise.toFixed(2) + ' м',
    sp.leftExtra > 0 ? '   • Левые столбы удлинены на +' + sp.leftExtra.toFixed(2) + ' м' : '   • Опоры одного уровня',
    '   • Обрешётка: труба 40×20 мм, шаг ' + sp.purlinStep.toFixed(2) + ' м (' + sp.purlinCount + ' ниток)',
    '4. КРОВЛЯ',
    '   • Материал: ' + MAT_NAMES[s.roofMaterial] + (s.roofMaterial === 'polycarbonate' ? ' 8 мм' : ' С21'),
    '   • Цвет: ' + roof.name + ' (' + s.roofColor.toUpperCase() + ')',
    '   • Площадь по развёртке: ' + sp.area.toFixed(1) + ' м²',
    '   • Боковые свесы: по 0.15 м',
    '5. МЕТАЛЛОКАРКАС',
    '   • Цвет: ' + frame.ral + ' ' + frame.name + ' (' + s.frameColor.toUpperCase() + ')',
    '   • Расчётная масса: ≈ ' + Math.round(sp.mass) + ' кг',
    L,
    '  ГАБАРИТЫ (Д×Ш×В): ' + sp.len.toFixed(2) + ' × ' + sp.w.toFixed(2) + ' × ' + sp.maxY.toFixed(2) + ' м',
    '  СТАТУС КОНСТРУКЦИИ: ' + (sp.ok ? '✓ ' : '⚠ ') + status,
    D
  ].join('\n');
}
async function copyText(t) {
  try { if (navigator.clipboard && window.isSecureContext) { await navigator.clipboard.writeText(t); return true; } } catch (e) {}
  try {
    const ta = document.createElement('textarea');
    ta.value = t; ta.style.cssText = 'position:fixed;left:-9999px;top:0';
    document.body.appendChild(ta); ta.focus(); ta.select();
    const ok = document.execCommand('copy'); ta.remove(); return ok;
  } catch (e) { return false; }
}
let lastFocus = null;
function openModal(text) {
  lastFocus = document.activeElement;
  $('exportText').textContent = text;
  $('exportArticle').textContent = spec.article;
  $('exportModal').hidden = false;
  $('btnCloseExport').focus();
}
function closeModal() {
  $('exportModal').hidden = true;
  if (lastFocus && lastFocus.focus) lastFocus.focus();
}

/* ═══════════════ toast ═══════════════ */
let toastTimer = null;
function toast(msg, type = 'ok') {
  const t = $('toast');
  $('toastText').textContent = msg;
  t.classList.toggle('warn', type === 'warn');
  t.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => t.classList.remove('show'), 2600);
}

/* ═══════════════ camera ═══════════════ */
function viewFrame(dir) {
  const h = spec ? spec.maxY : 3.3, w = spec ? spec.w : 5.3, l = spec ? spec.len : 5.4;
  const r = Math.hypot(w / 2, l / 2, h * 0.55) + 0.8;
  const dist = Math.min(150, Math.max(6, r / Math.sin(THREE.MathUtils.degToRad(camera.fov / 2)) * 0.92));
  const target = new THREE.Vector3(0, h * 0.42, 0);
  const pos = target.clone().add(new THREE.Vector3(...dir).normalize().multiplyScalar(dist));
  return { pos, target };
}
const isoView = () => viewFrame([0.72, 0.5, 0.85]);
function tweenTo(view, dur = 0.9) {
  controls.autoRotate = false;
  if (REDUCED || dur <= 0) {
    camera.position.copy(view.pos); controls.target.copy(view.target); tween = null; return;
  }
  tween = { p0: camera.position.clone(), p1: view.pos, t0: controls.target.clone(), t1: view.target, t: 0, dur };
}
const easeIO = t => t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
function stepTween(dt) {
  tween.t += dt / tween.dur;
  const k = tween.t >= 1 ? 1 : easeIO(tween.t);
  camera.position.lerpVectors(tween.p0, tween.p1, k);
  controls.target.lerpVectors(tween.t0, tween.t1, k);
  if (tween.t >= 1) tween = null;
}

/* ═══════════════ scene setup ═══════════════ */
function makeFluteTexture() {
  const c = document.createElement('canvas'); c.width = 64; c.height = 64;
  const g = c.getContext('2d');
  for (let x = 0; x < 64; x++) {
    const v = Math.round(158 + 70 * Math.sin(x / 64 * Math.PI * 2));
    g.fillStyle = `rgb(${v},${v},${v})`; g.fillRect(x, 0, 1, 64);
  }
  g.fillStyle = 'rgb(70,70,70)'; g.fillRect(0, 0, 2, 64);
  const t = new THREE.CanvasTexture(c);
  t.wrapS = t.wrapT = THREE.RepeatWrapping; t.anisotropy = 4;
  return t;
}
function makeStudioEnv() {
  const env = new THREE.Scene();
  const room = new THREE.Mesh(new THREE.BoxGeometry(30, 30, 30), new THREE.MeshBasicMaterial({ color: 0x8A97A6, side: THREE.BackSide }));
  env.add(room);
  const plane = new THREE.PlaneGeometry(1, 1);
  const panel = (hex, i, w, h, x, y, z, rx, ry) => {
    const m = new THREE.Mesh(plane, new THREE.MeshBasicMaterial({ color: new THREE.Color(hex).multiplyScalar(i) }));
    m.scale.set(w, h, 1); m.position.set(x, y, z); m.rotation.set(rx, ry, 0); env.add(m);
  };
  panel(0xFFFFFF, 9, 12, 6, 0, 14, 0, Math.PI / 2, 0);
  panel(0xFFE9D2, 5, 8, 10, -14, 4, 0, 0, Math.PI / 2);
  panel(0xDBEAFE, 4, 8, 10, 14, 4, 0, 0, -Math.PI / 2);
  panel(0xFFFFFF, 2.5, 10, 4, 0, 5, -14, 0, 0);
  const pmrem = new THREE.PMREMGenerator(renderer);
  const tex = pmrem.fromScene(env, 0.06).texture;
  pmrem.dispose();
  env.traverse(o => { if (o.geometry) o.geometry.dispose(); if (o.material) o.material.dispose(); });
  return tex;
}
function setupScene() {
  const host = $('canvasHost');
  renderer = new THREE.WebGLRenderer({ antialias: true, powerPreference: 'high-performance' });
  renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
  renderer.setSize(host.clientWidth || 800, host.clientHeight || 600, false);
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  renderer.shadowMap.autoUpdate = false;
  renderer.toneMapping = THREE.ACESFilmicToneMapping;
  renderer.toneMappingExposure = 1.06;
  renderer.outputColorSpace = THREE.SRGBColorSpace;
  host.appendChild(renderer.domElement);
  renderer.domElement.addEventListener('webglcontextlost', e => {
    e.preventDefault();
    showLoadError('Контекст WebGL потерян. Обновите страницу.');
  });

  scene = new THREE.Scene();
  scene.background = new THREE.Color(0xF1F5F9);
  scene.fog = new THREE.Fog(0xF1F5F9, 36, 160);
  scene.environment = makeStudioEnv();

  camera = new THREE.PerspectiveCamera(42, (host.clientWidth || 800) / (host.clientHeight || 600), 0.1, 500);
  camera.position.set(9, 6.5, 10.5);

  controls = new OrbitControls(camera, renderer.domElement);
  controls.enableDamping = true; controls.dampingFactor = 0.06;
  controls.maxPolarAngle = Math.PI / 2 - 0.02;
  controls.minDistance = 2.5; controls.maxDistance = 160;
  controls.target.set(0, 1.4, 0);
  controls.autoRotate = !REDUCED; controls.autoRotateSpeed = 0.55;
  controls.addEventListener('start', () => { controls.autoRotate = false; tween = null; });

  scene.add(new THREE.HemisphereLight(0xE8F1FA, 0xB7C2CC, 0.95));
  sun = new THREE.DirectionalLight(0xFFF1DE, 2.4);
  sun.position.set(14, 20, 9); sun.castShadow = true;
  sun.shadow.mapSize.set(2048, 2048);
  sun.shadow.bias = -0.00035; sun.shadow.normalBias = 0.025;
  scene.add(sun); scene.add(sun.target);
  const fill = new THREE.DirectionalLight(0xCFE0FF, 0.65);
  fill.position.set(-12, 9, -11); scene.add(fill);

  const ground = new THREE.Mesh(new THREE.PlaneGeometry(200, 200), new THREE.MeshStandardMaterial({ color: 0xE9EEF4, roughness: 0.96, metalness: 0 }));
  ground.rotation.x = -Math.PI / 2; ground.position.y = -0.02; ground.receiveShadow = true;
  scene.add(ground);
  grid = new THREE.GridHelper(200, 200, 0x94A3B8, 0xCBD5E1);
  grid.position.y = 0.002; grid.material.transparent = true; grid.material.opacity = 0.9;
  scene.add(grid);

  const flute = makeFluteTexture();
  M.frame = new THREE.MeshStandardMaterial({ color: state.frameColor, metalness: 0.35, roughness: 0.4, envMapIntensity: 0.9 });
  M.roofPoly = new THREE.MeshPhysicalMaterial({
    color: state.roofColor, transmission: 0.55, opacity: 0.78, transparent: true, roughness: 0.2,
    metalness: 0, ior: 1.586, thickness: 0.025, clearcoat: 0.6, clearcoatRoughness: 0.3,
    envMapIntensity: 0.7, side: THREE.DoubleSide, depthWrite: false, bumpMap: flute, bumpScale: 0.0035
  });
  M.roofCorr = new THREE.MeshStandardMaterial({ color: state.roofColor, roughness: 0.45, metalness: 0.6, envMapIntensity: 1.0, side: THREE.DoubleSide });
  M.pad = new THREE.MeshStandardMaterial({ color: 0xDCE3EB, roughness: 0.92, metalness: 0 });
  M.dim = new THREE.LineBasicMaterial({ color: 0xEA580C });
  M.ext = new THREE.LineBasicMaterial({ color: 0x64748B, transparent: true, opacity: 0.75 });
  M.arrow = new THREE.MeshBasicMaterial({ color: 0xEA580C });
}

/* ═══════════════ UI bindings ═══════════════ */
function bindRange(id, key) {
  const el = $(id);
  el.addEventListener('input', () => {
    state[key] = parseFloat(el.value);
    setFill(el); requestRebuild();
  });
}
function bindNum(id, key, sliderId) {
  const el = $(id), lim = LIM[key];
  const commit = () => {
    let v = parseFloat(el.value);
    if (!isFinite(v)) v = state[key];
    v = Math.min(lim.max, Math.max(lim.min, v));
    v = lim.step >= 1 ? Math.round(v) : Math.round(v * 10) / 10;
    state[key] = v;
    el.value = v;
    $(sliderId).value = v;
    setFill($(sliderId));
    requestRebuild();
  };
  el.addEventListener('change', commit);
  el.addEventListener('keydown', e => { if (e.key === 'Enter') el.blur(); });
}
function bindUI() {
  bindRange('postHeight', 'postHeight');
  bindRange('postSpacing', 'postSpacing');
  bindRange('trussSpan', 'trussSpan');
  bindRange('trussCount', 'trussCount');
  bindNum('postHeightNum', 'postHeight', 'postHeight');
  bindNum('postSpacingNum', 'postSpacing', 'postSpacing');
  bindNum('trussSpanNum', 'trussSpan', 'trussSpan');
  bindNum('trussCountNum', 'trussCount', 'trussCount');
  $('btnPostsMinus').addEventListener('click', () => { if (state.postsPerSide > LIM.postsPerSide.min) { state.postsPerSide--; requestRebuild(); } });
  $('btnPostsPlus').addEventListener('click', () => { if (state.postsPerSide < LIM.postsPerSide.max) { state.postsPerSide++; requestRebuild(); } });

  $$('.shape-card').forEach(b => b.addEventListener('click', () => {
    state.trussShape = b.dataset.shape; syncSelections(); requestRebuild();
  }));
  $$('.preset').forEach(b => b.addEventListener('click', () => {
    applyPreset(parseFloat(b.dataset.w), parseFloat(b.dataset.l));
  }));
  $$('.mat-card').forEach(b => b.addEventListener('click', () => {
    state.roofMaterial = b.dataset.roofmat; syncSelections(); requestRebuild();
  }));
  $$('[data-frame]').forEach(b => b.addEventListener('click', () => {
    state.frameColor = b.dataset.frame; M.frame.color.set(state.frameColor); syncSelections();
  }));
  $$('[data-roof]').forEach(b => b.addEventListener('click', () => {
    state.roofColor = b.dataset.roof;
    M.roofPoly.color.set(state.roofColor); M.roofCorr.color.set(state.roofColor);
    syncSelections();
  }));

  $('btnIso').addEventListener('click', () => tweenTo(isoView()));
  $('btnFront').addEventListener('click', () => tweenTo(viewFrame([0, 0.14, 1])));
  $('btnTop').addEventListener('click', () => {
    const f = viewFrame([0.001, 1, 0.001]); f.target.set(0, 0, 0); tweenTo(f);
  });
  $('btnResetCam').addEventListener('click', () => tweenTo(isoView()));
  $('btnDims').addEventListener('click', () => {
    showDims = !showDims;
    $('btnDims').classList.toggle('active', showDims);
    $('btnDims').setAttribute('aria-pressed', showDims);
    if (dimsGroup) dimsGroup.visible = showDims;
  });
  $('btnGrid').addEventListener('click', () => {
    showGrid = !showGrid;
    $('btnGrid').classList.toggle('active', showGrid);
    $('btnGrid').setAttribute('aria-pressed', showGrid);
    grid.visible = showGrid;
  });

  $('btnResetParams').addEventListener('click', () => {
    Object.assign(state, DEFAULTS);
    M.frame.color.set(state.frameColor);
    M.roofPoly.color.set(state.roofColor); M.roofCorr.color.set(state.roofColor);
    syncUI(false); rebuild(); tweenTo(isoView());
    toast('Параметры сброшены к заводским');
  });
  $('btnRandom').addEventListener('click', () => {
    const pick = a => a[Math.floor(Math.random() * a.length)];
    state.trussShape = pick(Object.keys(SHAPE_NAMES));
    state.postHeight = Math.round((1.8 + Math.floor(Math.random() * 43) * 0.1) * 10) / 10;   // 1.8…6.0
    state.postsPerSide = 2 + Math.floor(Math.random() * 11);                                  // 2…12
    state.postSpacing = Math.round((1.2 + Math.floor(Math.random() * 39) * 0.1) * 10) / 10;   // 1.2…5.0
    state.trussSpan = Math.round((2 + Math.floor(Math.random() * 71) * 0.2) * 10) / 10;       // 2.0…16.0
    state.trussCount = 3 + Math.floor(Math.random() * 48);                                    // 3…50
    const len = (state.postsPerSide - 1) * state.postSpacing + 0.4;
    if (Math.random() < 0.6) state.trussCount = Math.max(state.trussCount, Math.min(LIM.trussCount.max, Math.ceil(len / 1.15) + 1));
    state.frameColor = pick(FRAME_LIST).color;
    state.roofColor = pick(ROOF_LIST).color;
    state.roofMaterial = Math.random() < 0.5 ? 'polycarbonate' : 'corrugated';
    M.frame.color.set(state.frameColor);
    M.roofPoly.color.set(state.roofColor); M.roofCorr.color.set(state.roofColor);
    syncUI(false); rebuild(); tweenTo(isoView());
    toast('Случайная конфигурация применена');
  });

  $('btnExport').addEventListener('click', async () => {
    if (!spec) { toast('Сцена ещё загружается…', 'warn'); return; }
    const text = buildExportText();
    console.log('%cНАВЕС·CAD — Техническое задание', 'color:#EA580C;font-weight:bold;font-size:13px');
    console.log(text);
    const ok = await copyText(text);
    toast(ok ? 'ТЗ скопировано в буфер обмена и выведено в консоль' : 'ТЗ выведено в консоль · скопируйте из окна', ok ? 'ok' : 'warn');
    openModal(text);
  });
  $('btnCopyExport').addEventListener('click', async () => {
    const ok = await copyText($('exportText').textContent);
    toast(ok ? 'ТЗ скопировано в буфер обмена' : 'Не удалось скопировать — выделите текст вручную', ok ? 'ok' : 'warn');
  });
  $('btnDownloadExport').addEventListener('click', () => {
    const blob = new Blob([$('exportText').textContent], { type: 'text/plain;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url; a.download = 'TZ_' + spec.article.replace(/[^\wА-Яа-яЁё-]/g, '_') + '.txt';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1200);
    toast('Файл ТЗ сохранён');
  });
  $('btnCloseExport').addEventListener('click', closeModal);
  $('exportBackdrop').addEventListener('click', closeModal);
  document.addEventListener('keydown', e => { if (e.key === 'Escape' && !$('exportModal').hidden) closeModal(); });
}

/* ═══════════════ resize & render loop ═══════════════ */
function resize() {
  const host = $('canvasHost');
  const w = host.clientWidth, h = host.clientHeight;
  if (!w || !h) return;
  renderer.setSize(w, h, false);
  camera.aspect = w / h;
  camera.updateProjectionMatrix();
}
const clock = new THREE.Clock();
let fpsAcc = 0, fpsN = 0, statT = 0;
function loop() {
  requestAnimationFrame(loop);
  const dt = Math.min(clock.getDelta(), 0.05);
  if (tween) stepTween(dt);
  controls.update();
  renderer.render(scene, camera);
  fpsAcc += dt; fpsN++; statT += dt;
  if (statT > 0.5 && fpsAcc > 0) {
    $('statsChip').textContent = '▲ ' + (renderer.info.render.triangles / 1000).toFixed(1) + 'k · ' + Math.round(fpsN / fpsAcc) + ' FPS';
    fpsAcc = 0; fpsN = 0; statT = 0;
  }
}

/* ═══════════════ init ═══════════════ */
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function init() {
  setupScene();
  bindUI();
  syncUI(false);
  await Promise.race([document.fonts ? document.fonts.ready : Promise.resolve(), sleep(1300)]);
  rebuild();
  tweenTo(isoView(), 0);
  resize();
  renderer.render(scene, camera);
  window.__CANOPY_READY__ = true;
  $('loader').classList.add('done');
  new ResizeObserver(resize).observe($('canvasHost'));
  loop();
}
init().catch(err => {
  console.error('[НАВЕС·CAD] init failed:', err);
  showLoadError('Ошибка инициализации WebGL.<br>' + (err && err.message ? String(err.message).slice(0, 120) : 'Обновите браузер или устройство.'));
});

}