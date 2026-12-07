import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {bench} from './compare.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const lean=read('../concrete-positive/Positive22.lean'),decl=read('FourHundredRows.lean');
const encoded=lean.split('private def rows : Array Nat := #[')[1].split(']')[0].split(',').map(Number);
const rows=Array.from({length:22},()=>[]);
for(const m of decl.matchAll(/ofProgression (\d+) (\d+) (\d+) (\d+) (\d+) \(by decide\)/g)){
  const [,j,l,r,a,d]=m;
  const sites=[0,1,2,3].map(i=>Number(a)+i*Number(d));
  const required=sites.reduce((mask,v)=>mask|(1n<<BigInt(v)),0n);
  assert.equal(required,BigInt(l)|BigInt(r)|(1n<<BigInt(45+Number(j))));
  assert(Number(d)>0&&sites[3]<67&&Math.min(...sites.filter(v=>v>=45))===45+Number(j));
  rows[Number(j)].push([Number(l),r,Number(a),Number(d)]);
}
assert.equal(rows.flat().length,400);
const {lefts}=JSON.parse(read('../whole-right/terminal/index.json'));
const r=bench({root:17692,encoded},rows,lefts);
assert.deepEqual([r.precomputed.words,r.precomputed.nodes,r.precomputed.incidences,r.precomputed.rejected],
                 [1883,8123638,52677,4429918]);
console.log(JSON.stringify(r,null,2));
