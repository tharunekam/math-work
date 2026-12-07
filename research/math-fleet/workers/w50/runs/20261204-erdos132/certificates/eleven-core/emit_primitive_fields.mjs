import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const base = path.dirname(fileURLToPath(import.meta.url));
const read = name => fs.readFileSync(path.join(base, name), 'utf8');
const charts = JSON.parse(read('four-coefficient-spokes.json'));
const factors = new Map(JSON.parse(read('exact-projective-fields.json')).map(row => [row.id, row]));
const changes = new Map();
for (const m of read('FieldReparamData.lean').matchAll(/^def r(\d+_\d+) : Change := ⟨(.*)⟩$/gm)) {
  changes.set(m[1], JSON.parse('[' + m[2] + ']'));
}
const pages = new Map();
const receipt = {charts: 0, monic: 0, nonmonic: 0, rawIdentities: 0, paletteIdentities: 0, bySize: {}, byLeading: {}, byFirst: {}};
const eq = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const bump = (group, key) => { group[key] = (group[key] || 0) + 1; };
function affine(a, b, coefficients) {
  let result = [];
  for (const c of [...coefficients].reverse()) {
    const t = [BigInt(c), ...result.map(v => a * v)];
    result.forEach((v, i) => { t[i] += b * v; });
    result = t;
  }
  return result;
}
function validate(lhs, rhs, name) {
  if (lhs.length !== rhs.length || lhs.some((v, i) => v !== rhs[i])) throw Error(name);
}
for (const [k, chart] of charts.entries()) {
  const key = chart.id + '_' + chart.index;
  const name = 'r' + key;
  const [a, b, v, original, normalized, oldPalette, newPalette] = changes.get(key);
  const raw = factors.get(chart.id).fields[chart.index];
  const f = raw.defining_factor;
  const L = BigInt(f.at(-1)), A = BigInt(a), B = BigInt(b), V = BigInt(v);
  const h = raw.ratios[0][0];
  if (L <= 0n || A <= 0n || V <= 0n || h <= 0 || f.length < 2 || !eq(f.length, original.length) ||
      !eq(oldPalette, raw.ratios) || !eq(normalized, [...chart.modulus, 1]) || !eq(newPalette, chart.palette) ||
      !eq(oldPalette[0], [h, ...Array(f.length - 2).fill(0)]) || newPalette.length !== 4) throw Error(key);
  validate(affine(L, 0n, original), f.map(c => BigInt(c) * L ** BigInt(f.length - 2)), key);
  validate(affine(A, B, original), normalized.map(c => BigInt(c) * A ** BigInt(f.length - 1)), key);
  for (let j = 0; j < 4; j++) {
    validate(affine(A, B, oldPalette[j]), newPalette[j].map(c => BigInt(c) * V), key);
    receipt.paletteIdentities++;
  }
  receipt.charts++;
  receipt.rawIdentities++;
  receipt[L === 1n ? 'monic' : 'nonmonic']++;
  bump(receipt.bySize, chart.n); bump(receipt.byLeading, Number(L)); bump(receipt.byFirst, h);
  const n = Math.floor(k / 8), model = 'Erdos132.FieldSpoke.Data.' + name;
  if (!pages.has(n)) pages.set(n, 'import FieldPrimitive\nimport FieldReparamData\nimport FieldSpokePage' + n +
    '\n\nnamespace Erdos132.FieldReparam.PrimitiveData\nset_option maxRecDepth 90000\n');
  pages.set(n, pages.get(n) + '\ndef p' + key + ' : Primitive := ⟨' + JSON.stringify(f) + ',' + L + ',' + h + '⟩\n' +
    'theorem primitive_' + key + ' : (p' + key + ').check Data.' + name + '=true := by decide +kernel\n' +
    'theorem matches_' + key + ' : matches Data.' + name + ' ' + model + '=true := by decide +kernel\n' +
    '#print axioms primitive_' + key + '\n#print axioms matches_' + key + '\n');
}
if (changes.size !== charts.length || charts.length !== 159 || receipt.nonmonic !== 93 || receipt.paletteIdentities !== 636) throw Error('incomplete binding');
const folder = path.join(base, 'primitive');
fs.mkdirSync(folder, {recursive: true});
for (const [n, page] of pages) fs.writeFileSync(path.join(folder, 'FieldPrimitivePage' + String(n).padStart(2, '0') + '.lean'),
  page + '\nend Erdos132.FieldReparam.PrimitiveData\n');
fs.writeFileSync(path.join(folder, 'coefficient-audit.json'), JSON.stringify(receipt, null, 2) + '\n');
