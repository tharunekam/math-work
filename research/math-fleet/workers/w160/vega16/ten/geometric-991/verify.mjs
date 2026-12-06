import { strict as assert } from 'node:assert';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const read = path => readFileSync(join(here, path), 'utf8');
function git(source) {
  return createHash('sha1').update('blob ' + Buffer.byteLength(source) + '\0').update(source).digest('hex');
}
function pinned(path, oid) {
  const data = read(path);
  assert.equal(git(data), oid);
  return JSON.parse(data);
}
const c = pinned('certificate.json', '21749ada28a2ffa0442fa229f82c463df0918ae4');
const poly = pinned('../polytope.json', '147a8b576d5cbc480925b2a558ae83a712ed0213');
const tri = pinned('../triangulation.json', '6d0564e4551d907108e911253a353e72c5e126cd');
const worklist = JSON.parse(read('../proper-leaf-direct/native-worklist-945.json'));
const lean = read('MeshFifteen.lean');
const literals = new Map([...lean.matchAll(/^def (\w+) : [^\n=]+ := (!\[[^\n]+)$/gm)]
  .map(m => [m[1], JSON.parse(m[2].replaceAll('![','['))]));
for (const [name, key] of Object.entries({
  labels:'original_simplices', globalVertex:'vertex_ids', vertex:'vertices', indices:'local_vertex_indices',
  action:'automorphism', normal:'normals', witness:'separator_index',
})) assert.deepEqual(literals.get(name),c[key]);

const ids = c.original_simplices, indices = c.local_vertex_indices, a = c.automorphism;
assert.deepEqual(ids, worklist.remaining_geometric.unique_ids);
assert.equal(new Set(ids).size, 15);
assert.equal(tri.simplices.length - ids.length, 991);
assert.equal(c.vertices.length, 24);
assert.equal(c.normals.length, 12);
c.vertex_ids.forEach((id,i) => assert.deepEqual(poly.vertices[id],c.vertices[i]));
ids.forEach((id,i) => assert.deepEqual(tri.simplices[id],indices[i].map(j=>c.vertex_ids[j])));
assert.deepEqual(a.map(i => a[i]), Array.from({length:10},(_,i)=>i));
const undirected = ([u,v]) => [Math.min(u,v),Math.max(u,v)].join(',');
const edges = poly.graphs.find(g=>g.key===poly.target).edges;
assert.deepEqual(edges.map(undirected).sort(),edges.map(([u,v])=>undirected([a[u],a[v]])).sort());
const dot=(x,y)=>x.reduce((sum,n,j)=>sum+BigInt(n)*BigInt(y[j]),0n);
for (const v of c.vertices) {
  const moved=a.map(i=>v[i]);
  assert.equal(moved.reduce((t,n)=>t+n,0),60);
  assert(poly.constraints.every(row=>dot(row,moved)>=0n));
}
let decisions=0;
const usage=Array(c.normals.length).fill(0);
for (let s=0;s<ids.length;s++) for (let d=0;d<ids.length;d++) {
  const k=c.separator_index[s][d], n=c.normals[k];
  const source=indices[s].map(j=>dot(n,a.map(x=>c.vertices[j][x])));
  const donor=indices[d].map(j=>dot(n,c.vertices[j]));
  assert(source.every(z=>z<=0n) && source.some(z=>z<0n) && donor.every(z=>z>=0n));
  usage[k]++; decisions++;
}
assert(usage.every(n=>n>0));
console.log(JSON.stringify({original_cells:tri.simplices.length, ordinary_cells:991,
  exceptional_cells:ids, geometric_pairs:decisions, normal_usage:usage,
  checked_vertex_values:decisions*20, eligible_vertices:c.vertices.length,
  transformed_heavy_row_values:c.vertices.length*poly.constraints.length}));
