import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {ordinateRange} from './verify-ordinate-census.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
function compact(r){
 return [r.abc,r.marks,r.classes.map(q=>{
  if(q.method==='paired'&&Object.keys(q).length===4)return [0,...q.squarefree,q.orbit_pairs,q.max_index];
  if(q.method==='single'&&Object.keys(q).length===5)return [1,...q.squarefree,q.orbits,q.stage,q.modular_tests];
  return q;
 })];
}
const original=ordinateRange(1,100000,2);
assert.equal(original.work,9815852);assert.equal(original.factorizations,22103579);
const charts=[...new Map(original.hits.map(z=>[String(z.abc),z.abc])).values()].sort((a,b)=>a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
assert.equal(charts.length,5042);
const ref=read('./two-small-ordinates-summary.json');
let total=0,squareclasses=0,marks=0;const frequency={};
for(const block of ref.chunks){
 const rows=read('./'+block.file);
 assert.equal(createHash('sha256').update(JSON.stringify(rows)).digest('hex'),block.sha256);assert.equal(rows.length,block.count);
 for(const row of rows){
  const [abc,points,fields]=row;assert.deepEqual(abc,charts[total++]);
  assert.deepEqual(compact(genericCover(abc)),row);
  for(const [xx,yy] of points){const x=BigInt(xx),y=BigInt(yy);assert(x>0n&&y>0n);assert.equal(abc.reduce((z,a)=>z*(1n+x*BigInt(a)),1n),y*y);}
  frequency[points.length]=(frequency[points.length]||0)+1;marks+=points.length;squareclasses+=fields.length;
 }
}
assert.deepEqual({charts:total,squareclasses,marks,frequency},ref.totals);console.log(JSON.stringify(ref.totals));
