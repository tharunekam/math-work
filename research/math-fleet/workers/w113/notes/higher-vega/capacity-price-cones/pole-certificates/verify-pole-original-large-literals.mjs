import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {physicalAdj, exactPhysical, vHull} from './verify-pole-physical-skeleton.mjs';
import {rankMod} from './verify-pole-extreme-fibers.mjs';

const sources = new Map([[297, [7, 5030]], [299, [192, 5638]]]);
const representative = Number(process.argv[2]);
const packetName = process.argv[3];
if (!sources.has(representative) ||
    !new RegExp('^pole-' + representative + '-facets-[0-9-]+-exact[.]json[.]gz[.]b64$').test(packetName)) {
  throw Error('Expected representative and its own literal packet filename');
}
const here = name => new URL(name, import.meta.url);
const [mask, count] = sources.get(representative);
const source = JSON.parse(fs.readFileSync(here('pole-physical-skeleton-input.json'), 'utf8')).find(p => p.u === mask);
const rows = exactPhysical(mask, source);
const rays = vHull(rows, {cap: 60000}).V;
if (rays.length !== count) throw Error('Wrong original physical cone');
const packet = JSON.parse(gunzipSync(Buffer.from(fs.readFileSync(here(packetName), 'utf8').trim(), 'base64')));
if (packetName !== 'pole-'+representative+'-facets-'+packet.faces.join('-')+'-exact.json.gz.b64') throw Error('Wrong original flag');
const allIds = rays.map((_, i) => i);
const units = Array.from({length: 16}, (_, i) => Array.from({length: 16}, (_, j) => Number(i === j)));
const dot = (a, b) => a.reduce((sum, value, i) => sum + value * b[i], 0);
const incidence = units.concat(rows).map(row => new Set(allIds.filter(i => dot(rays[i], row) === 0)));
let face = allIds;
const ancestors = [];
for (const requested of packet.faces) {
  const candidates = incidence.map((set, index) => ({index, members: face.filter(i => set.has(i))}))
    .filter(f => f.members.length && f.members.length < face.length)
    .sort((a,b) => b.members.length-a.members.length);
  const facets = [];
  for (const f of candidates) {
    if (!facets.some(g => f.members.every(i => g.set.has(i)))) facets.push({...f, set: new Set(f.members)});
  }
  let apex, score = Infinity;
  for (const i of face) {
    const value = facets.reduce((s,f) => s + (f.set.has(i) ? 0 : f.members.length**3), 0);
    if (!Number.isSafeInteger(value)) throw Error('Pulling score range');
    if (value < score) { score = value; apex = i; }
  }
  const next = facets.find(f => f.index === requested);
  if (!next || next.set.has(apex)) throw Error('Flag is not a pulling child');
  ancestors.push(apex);
  face = next.members;
}
const ids = face.concat(ancestors);
const vertices = ids.map(i => rays[i]);
if (JSON.stringify(packet.original_ids) !== JSON.stringify(ids) ||
    JSON.stringify(packet.physical_vertices) !== JSON.stringify(vertices) || rankMod(vertices) !== 16) {
  throw Error('Physical ray or rank mismatch');
}
const masks = physicalAdj();
const masses = vertices.map(w => w.reduce((s,x)=>s+x,0));
const policies = packet.tables.map(t => {
  if (typeof t.multiplicity !== 'string' || !/^[1-9][0-9]*$/.test(t.multiplicity)) throw Error('Multiplicity');
  if (t.doubled_halves.length !== ids.length) throw Error('Missing physical half');
  const price = t.doubled_halves.map((h,i) => {
    if (h.length !== 16 || h.some((a,j) => !Number.isSafeInteger(a) || a<0 || a>2*vertices[i][j]) ||
        h.reduce((s,a)=>s+a,0) !== masses[i]) throw Error('Physical half');
    return masks.map(m => h.reduce((s,x,j)=>s+(((m>>j)&1) ? x : 0),0));
  });
  return {w: BigInt(t.multiplicity), h: t.doubled_halves, price};
});
const total = policies.reduce((s,p)=>s+p.w,0n);
if (!total) throw Error('No positive physical policies');
let least = null, checks = 0;
for (let i=0; i<ids.length; i++) for (let j=0; j<=i; j++) {
  let cross = 0n;
  for (const p of policies) {
    const coefficient = dot(p.h[i], p.price[j]);
    if (!Number.isSafeInteger(coefficient)) throw Error('Integer cross-product range');
    cross += p.w * BigInt(coefficient);
  }
  const residual = 4n*total*BigInt(masses[i])*BigInt(masses[j])-25n*cross;
  if (residual<0n) throw Error('Negative residual at '+ids[i]+','+ids[j]);
  if (least === null || residual<least) least=residual;
  checks++;
}
if (checks !== packet.exact_polarized_checks || least !== BigInt(packet.min_residual)) throw Error('Summary mismatch');
console.log(JSON.stringify({representative, support_mask: mask, source_cone_rays: count,
  original_facets: packet.faces, physical_generators: ids.length, projective_dimension: 15,
  positive_tables: policies.length, total_decimal_multiplicity: String(total),
  exact_polarized_inequalities: checks, least_residual: String(least)}, null, 2));
