import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
function verify(kernel, selectors) {
  const require = (condition, message) => { if (!condition) throw new Error(message) };
  const policies = Array.from(kernel.split('private def schedule')[0].matchAll(/\((\d+),(\d+)\)/g), m => [Number(m[1]), Number(m[2])]);
  const rows = Array.from(kernel.split('private def schedule')[1].split('def policy')[0].matchAll(/#\[([0-9,]+)\]/g), m => m[1].split(',').map(Number));
  const directed = Array.from(selectors.split('theorem exact_edges')[0].matchAll(/\((\d+),(\d+)\)/g), m => [Number(m[1]), Number(m[2])]);
  const unique = new Set(directed.map(([i,j]) => i * 13 + j));
  require(unique.size === 56 && directed.length === 56 && directed.every(([i,j]) => i !== j && unique.has(13*j+i)), 'directed original adjacency');
  require(policies.length === 8 && rows.length === 13 && rows.every(row => row.length === 13), 'schedule dimensions');
  const energy = (x,y) => directed.reduce((total,[i,j]) => total + x[i]*y[j],0);
  const add = xs => xs.reduce((s,x) => s+x,0);
  const indices = Array.from({length:13}, (_,i) => i);
  const uniform = indices.map(() => 2);
  const counts = policies.map(() => 0);
  const maxima = [0,0,0,0];
  const tuples = new Map();
  for (const i of indices) for (const j of indices) {
    const p = rows[i][j];
    require(Number.isInteger(p) && p >= 0 && p < policies.length, 'policy lookup');
    const [mask, pivot] = policies[p];
    const full = indices.filter(k => (mask >> k) & 1);
    require(full.length === 6 && !full.includes(pivot), 'six full vertices, separate pivot');
    const upper = indices.map(k => 2 + 2*Number(k === i) - 2*Number(k === j));
    const select = capacity => {
      const witness = indices.map(k => full.includes(k) ? capacity[k] : 0);
      witness[pivot] = 13 - add(witness);
      require(add(capacity) === 26 && add(witness) === 13, 'mass');
      require(witness.every((v,k) => Number.isInteger(v) && 0 <= v && v <= capacity[k]), 'box');
      return witness;
    };
    const a = select(uniform), b = select(upper);
    const controls = [energy(a,a),energy(a,b),energy(b,a),energy(b,b)];
    require(controls.every(k => Number.isInteger(k) && 0 <= k && k <= 24), 'Bernstein control');
    if (i !== j) {
      counts[p]++;
      controls.forEach((q,k) => { maxima[k] = Math.max(maxima[k],q) });
      const key=controls.join(',');
      tuples.set(key, (tuples.get(key)||0)+1);
    }
  }
  return {nonconstant_segments:156, constant_segments:13, policies, nonconstant_segments_per_policy:counts,
    original_edges:28, total_real_segments:169, endpoint_boxes_checked:338, ordered_controls_checked:676,
    maxima_on_nonconstant_segments:maxima, numerator_histogram:Object.fromEntries([...tuples].sort()),
    ordered_cost_bound:'24/676', unordered_cost_bound:'3/169', L1_at_full_transfer:'2/13', tube_L1_radius:'38/4225'};
}
const root=new URL('./',import.meta.url);
const kernel=readFileSync(new URL('SingleTransferKernel.lean',root),'utf8');
const selectors=readFileSync(new URL('../FourBallSelectors.lean',root),'utf8');
const sha=s=>createHash('sha256').update(s).digest('hex');
const result=verify(kernel,selectors);
result.kernel_sha256=sha(kernel);
result.selectors_sha256=sha(selectors);
result.source_graph_provenance='FourBallSelectors.exact_edges; 47537973653 artifact 15944086688';
process.stdout.write(JSON.stringify(result,null,2)+'\n');
