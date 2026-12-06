/** Reconstruct every word of all sixteen central-prefix classes from the original
 * population-21 census and exclude every compatible twenty-point left selection. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {exactCap23} from './raw_split.mjs';
import {matrixColumns} from './matrix_cover.mjs';
import {implicitMatrix} from './implicit_matrix.mjs';

function enumerateClass(key,caps,reference) {
  const at=Array.from({length:45},()=>[]);
  for(let third=0;third<45;third++)for(let d=1;d*2<=third&&third+d<45;d++){
    const need=[third-2*d,third-d,third];
    let lo=0,hi=0;
    for(const p of need){if(p<32)lo|=1<<p;else hi|=1<<(p-32);}
    const tail=third+d;
    at[third].push([lo,hi,tail<32?1<<tail:0,tail<32?0:1<<(tail-32)]);
  }
  let first=0,second=0,nodes=0;
  const found=[];
  for(let p=0;p<12;p++)for(const [lo,hi,bl,bh] of at[p])if((key&lo)===lo && !hi){first|=bl;second|=bh;}
  function visit(p,lo,hi,bl,bh,k){
    nodes++;
    if(k===0){found.push((lo>>>0)+hi*2**32);return 1;}
    if(p===45 || caps[45-p]<k)return 1;
    let size=1+visit(p+1,lo,hi,bl,bh,k);
    if(!(p<32?(bl&(1<<p)):(bh&(1<<(p-32))))){
      const nextlo=p<32?lo|(1<<p):lo,nexthi=p<32?hi:hi|(1<<(p-32));
      let nbl=bl,nbh=bh;
      for(const [l,h,b,c] of at[p])if((l&nextlo)===l&&(h&nexthi)===h){nbl|=b;nbh|=c;}
      size+=visit(p+1,nextlo,nexthi,nbl,nbh,k-1);
    }
    return size;
  }
  visit(12,key,0,first,second,21-(key.toString(2).match(/1/g) || []).length);
  found.sort((a,b)=>a-b);
  if(found.length!==reference.length || found.some((w,i)=>w!==reference[i]))throw Error('class mismatch '+key);
  return {key,nodes,words:found.length,initial_banned:(first>>>0)+second*2**32,first:found[0],last:found[found.length-1]};
}

const capacities=JSON.parse(readFileSync(new URL('../census/maxima-through-45.json',import.meta.url))).caps;
const independent=JSON.parse(readFileSync(new URL('matrix/rank20-class-enumeration.json',import.meta.url)));
const plan=JSON.parse(readFileSync(new URL('matrix/rank20-central-classes.json',import.meta.url)));
const chosen=JSON.parse(readFileSync(new URL('matrix/rank20-class1461.json',import.meta.url)));
const groups=new Map(plan.classes.map(row=>[row.key,[]]));
let total=0;
physicalWords(21,word=>{
  total++;
  groups.get(word%4096)?.push(word);
});
assert.equal(total,8281508);
const caps=exactCap23();
for(const row of plan.classes){
  const words=groups.get(row.key);
  assert.equal(words.length,row.words);
  assert.equal(words[0],row.first);
  assert.equal(words.at(-1),row.last);
  assert.deepEqual(enumerateClass(row.key,capacities,words),independent.find(r=>r.key===row.key));
  const report=implicitMatrix(20,matrixColumns(words),caps,20);
  assert.equal(report.nodes,row.nodes);
  if(row.key===1461){
    assert.deepEqual(words,chosen.words);
    assert.deepEqual(report,chosen.report);
  }
  console.log(JSON.stringify({prefix:row.key,words:words.length,nodes:report.nodes}));
}
