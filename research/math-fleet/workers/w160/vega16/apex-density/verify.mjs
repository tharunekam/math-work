// Run with Node.js 20+ and no packages. The argument is the original vega16 directory.
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

const root = process.argv[2];
if (!root) throw new Error('Usage: node verify.mjs ORIGINAL_VEGA16_DIRECTORY');
const local = name => JSON.parse(fs.readFileSync(new URL(name, import.meta.url), 'utf8'));
const inputs = local('inputs.json');
const receipt = local('receipt.json');
function original(name) {
  const bytes = fs.readFileSync(path.join(root, name));
  const hash = createHash('sha1').update('blob '+bytes.length).update(Uint8Array.of(0)).update(bytes).digest('hex');
  assert.equal(hash, inputs[name], name);
  return bytes.toString('utf8');
}
const json = name => JSON.parse(original(name));
const graph = json('graph-audit.json');
const rows = Object.keys(inputs).filter(name => name.startsWith('capacity-polytope/')).sort()
  .flatMap(name => original(name).trim().split('\n').map(line => line.split(' | ')[0].split(' ').map(Number)));
const n = rows.length;
const x = Int32Array.from(rows.flat());
const degree = new Int32Array(16*n);
const masses = Int32Array.from(rows.map(v => v.reduce((s,t) => s+t, 0)));
const supports = rows.map(v => v.reduce((s,t,i) => t ? s | (1<<i) : s, 0));
const tables = [json('support-homomorphisms.json').maximal_homomorphic_masks,
  json('nine/support-extension.json').maximalHomomorphisms, json('ten/support-extension.json').maximalHomomorphisms,
  json('circular/support-extension.json').maximalHomomorphisms];
const rejected = new Set(json('support-feasibility.json').rejected_supports_and_dual_indices.map(x=>x[0]));
const nonfolding = new Set(json('thirteen/folds.json').no_homomorphism);

assert.equal(n, 19688);
assert.equal(Math.max(...masses), 180);
for (let i=0; i<n; i++) {
  const w=rows[i], mass=masses[i];
  assert.equal(w.length,16);
  assert.ok(w.every(v=>Number.isSafeInteger(v) && v>=0) && mass>0);
  for (const [a,b] of graph.edges) {
    degree[16*i+a] += w[b];
    degree[16*i+b] += w[a];
  }
}
let strict=0, tight=[], diagTight=0, minSlack=Infinity, maxSlack=-Infinity;
for (let i=0; i<n; i++) {
  const a=degree.subarray(16*i,16*i+16);
  for (let j=i; j<n; j++) {
    let mixed=0;
    for (let k=0; k<16; k++) mixed += a[k]*x[16*j+k];
    const den=masses[i]*masses[j];
    const slack=100*mixed-21*den;
    assert.ok(slack>=0);
    if (!slack) tight.push([i,j]); else strict++;
    minSlack=Math.min(minSlack,slack); maxSlack=Math.max(maxSlack,slack);
    if (i===j) {
      assert.ok(90*mixed>=23*den);
      if (90*mixed===23*den) diagTight++;
    }
  }
}
assert.deepEqual(tight, receipt.equality_indices);
assert.equal(strict,receipt.strict);
assert.equal(minSlack,0);
assert.equal(maxSlack,receipt.max_slack);
assert.ok(diagTight>0);

// Boolean subset sums simultaneously collect the vertex witnesses of each support face.
const cap=Array.from({length:16},()=>new Int32Array(65536)), count=new Int32Array(65536);
for (let i=0; i<n; i++) {
  const m=supports[i]; count[m]++;
  for (let k=0; k<16; k++) cap[k][m]+=rows[i][k];
}
for (let bit=1; bit<65536; bit*=2) {
  for (let m=0; m<65536; m++) if (m&bit) {
    count[m]+=count[m^bit];
    for (let k=0; k<16; k++) cap[k][m]+=cap[k][m^bit];
  }
}
const independentSets=[];
for (let a=1; a<65536; a++) {
  let neighbors=0;
  for (const [u,v] of graph.edges) {
    if (a>>u&1) neighbors|=1<<v;
    if (a>>v&1) neighbors|=1<<u;
  }
  if (!(a&neighbors)) independentSets.push([a,neighbors]);
}
let expansionTests=0;
const nonexpanding=[];
const total=Array.from({length:5},()=>({coarse:0,closed:0,strict:0,strict_by_size:{}}));
const postWagnerFailures=[], hardApex=[];
for (let m=0; m<65536; m++) {
  if (!(m&255) || ![[8,9],[11,12],[9,14],[12,15]].every(([a,b]) => m&((1<<a)|(1<<b)))) continue;
  let idx=tables.findIndex(t=>t.some(r=>(r.mask&m)===m));
  if(idx<0) idx=4;
  const group=total[idx]; group.coarse++;
  if (count[m]) group.closed++;
  const w=cap.map(a=>a[m]), mass=w.reduce((s,x)=>s+x,0);
  const actual=w.reduce((s,x,i)=>x?s|(1<<i):s,0);
  const weight=k=>w.reduce((s,x,i)=>s+((k>>i)&1)*x,0);
  const feasible=actual===m && 2*weight(255)>mass &&
    graph.maximal_independent_masks.every(k=>5*weight(k)<2*mass);
  assert.ok(w[8]+w[10]+w[12]+w[15]<=w[9]+w[11]+w[13]+w[14]);
  if (!feasible) { if (idx>0) postWagnerFailures.push(m); continue; }
  const q=2*graph.edges.reduce((s,[a,b])=>s+w[a]*w[b],0);
  assert.ok(Number.isSafeInteger(25*q) && Number.isSafeInteger(4*mass*mass) && 25*q>4*mass*mass);
  group.strict++;
  const size=w.filter(x=>x>0).length;
  group.strict_by_size[size]=(group.strict_by_size[size]??0)+1;
  if(idx===4) {
    for (const [a,nb] of independentSets) if ((a&m)===a) {
      expansionTests++;
      if (3*weight(a)>=2*weight(nb)) nonexpanding.push([m,a,nb&m]);
    }
  }
  if(idx===4 && (m&54783)===m) { assert.ok(nonfolding.has(m)); hardApex.push(m); }
}
assert.deepEqual(total, receipt.linear_support_strata);
assert.deepEqual(new Set(postWagnerFailures),rejected);
assert.deepEqual(hardApex,receipt.feasible_residuals_under_54783);
assert.deepEqual(nonexpanding,[[22015,16384,5376],[54783,16384,38144]]);
assert.equal(expansionTests,116384);
console.log(JSON.stringify({vertices:n,pairs:n*(n+1)/2,strict_pairs:strict,tight_pairs:tight.length,
  diagonal_equal:diagTight,strict_supports:total.reduce((s,g)=>s+g.strict,0),post_four:total[4].strict,hardApex,expansionTests,nonexpanding},null,2));
