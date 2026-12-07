import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {extendPhysical} from './extend.mjs';

const report=JSON.parse(readFileSync(new URL('census.json',import.meta.url),'utf8'));
function valid(w) {
  for(let d=1;3*d<23;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))return false;
  return true;
}
const masks=[];let considered=0,impossible=0;
for(let w=(1<<14)-1;w<2**23;) {
  considered++;if(valid(w))masks.push(w);
  const low=w&-w,next=w+low;w=next+Math.floor(((next^w)/low)/4);
}
for(const m of masks)for(let i=0;i<23;i++)if(!(m&(1<<i))&&!valid(m|(1<<i)))impossible++;
assert.equal(considered,817190);assert.equal(impossible,108);
assert.deepEqual(masks,report.initial_masks);
const bit=Array.from({length:90},(_,j)=>1n<<BigInt(j));
for(const target of [41,40,39]) {
  for(const [i,m] of masks.entries()) {
    const seed=bit.filter((_,j)=>j<45&&j%2===0&&(m&(1<<(j/2)))).reduce((a,b)=>a|b,0n);
    assert.deepEqual(extendPhysical(seed,target),report.levels[target][i]);
  }
}
const forty=report.levels[40].flatMap(x=>x.answers);
const thirtyNine=report.levels[39].flatMap(x=>x.answers);
assert.equal(forty.length,1);assert.equal(new Set(thirtyNine).size,337);
const winner=BigInt(forty[0]),shapes={};let extensions=0;
for(const s of thirtyNine){
  const w=BigInt(s);const a=bit.slice(0,45).filter(x=>w&x).length;
  const key=a+'+'+(39-a);shapes[key]??=[0,0];
  let found=0;
  for(let i=0;i<90;i++){
    if(w&bit[i])continue;
    const v=w|bit[i];let ok=true;
    for(let d=1n;d<=29n;d++)if(v&(v>>d)&(v>>(2n*d))&(v>>(3n*d))){ok=false;break;}
    if(ok){assert.equal(v,winner);found++;}
  }
  assert.equal(found,Number((w&winner)===w));extensions+=found;shapes[key][found]++;
}
assert.deepEqual(shapes,report.one_point_extensions.left_right_and_extensions);
assert.equal(extensions,26);
console.log(JSON.stringify({first_23_even_masks:masks.length,maximum:40,attainers:1,boards_at_39:337,
  globally_maximal_at_39:337-extensions,explicit_39_SHA256:createHash('sha256').update(JSON.stringify(thirtyNine)).digest('hex')}));
