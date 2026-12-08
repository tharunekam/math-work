import { PP, Z0, Z1, differences, minus, plus, rows, scale, times } from './sharp-stars-generic-rank.mjs';
import { actualLists, comparisons, inside, permittedRows, primitive, resultants, strip, survivors, sylvester, zgcd } from './sharp-stars-low-order.mjs';
import { allRootBoxes, verifyCandidateAt } from './sharp-stars-eleven-distances.mjs';

const previous=survivors(resultants,2), finite=actualLists(previous);
function conjugateNorm(i,j){
 const e=differences.find(q=>(q.i===i&&q.j===j)||(q.i===j&&q.j===i));if(!e)throw Error('unlisted row pair');
 const A=e.p.map(x=>x[0]),B=e.p.map(x=>x[1]);
 function product(a,b){const q=Array.from({length:a.length+b.length},()=>[]);for(let h=0;h<a.length;h++)for(let l=0;l<b.length;l++)q[h+l]=plus(q[h+l],times(a[h],b[l]));return q;}
 const aa=product(A,A),bb=product(B,B);
 const out=Array.from({length:Math.max(aa.length,bb.length)},(_,c)=>minus(aa[c]||[],times(PP,bb[c]||[])));while(out.length&&!out.at(-1).length)out.pop();return out;
}
const oldCount=comparisons.length, unseen={};
for(const targetName of ['ay','xy']){
 unseen[targetName]=[];
 for(const label of permittedRows){
 const i=rows.findIndex(v=>v.name===targetName),j=rows.findIndex(v=>v.name===label), pos=comparisons.length;
 comparisons.push({f:conjugateNorm(i,j)});unseen[targetName].push(pos);
 }
}
const named=new Map(),swap=[Z1,minus(Z1,Z0),scale(Z0,3)],swapIndex=comparisons.length;
comparisons.push({f:swap});
const zeroRanks=[],cache=new Map();
function elimination(i,j){
 const key=i+','+j;if(cache.has(key))return cache.get(key);
 const a=comparisons[i].f,b=comparisons[j].f;
 const p=(a.length===1&&b.length===1)?zgcd(a[0],b[0]):primitive(sylvester(a,b));
 const res=p.length?strip(p):null;cache.set(key,res);return res;
}
function addTarget(r,tuple){
 if(!r||r.length<2)return;
 const key=r.join(',');if(!named.has(key))named.set(key,{p:key,sets:[],ok:inside(r)>0});
 const s=named.get(key);if(s.ok)s.sets.push(tuple);
}
for(let i=0;i<oldCount;i++){
 if(!actualLists({polys:[{p:'',sets:[[i]]}]}).length)continue;
 if(comparisons[i].f.length<2)continue;
 for(const a of unseen.ay){
  const r=elimination(i,a);
  if(r){addTarget(r,[i,a]);continue;}
  let ny=0;for(const b of unseen.xy){
   const other=elimination(i,b);if(other){addTarget(other,[i,a,b]);continue;}
   const ax=elimination(a,b);if(ax){addTarget(ax,[i,a,b]);continue}
   ny++;zeroRanks.push([i,a,b]);
  }
 }
}
const swap12=[];for(const a of unseen.ay.concat(unseen.xy)){const r=elimination(swapIndex,a);if(!r)throw Error('unrestricted dual axial');if(inside(r))swap12.push({p:r.join(','),sets:[[swapIndex,a]]});}
const nonzeros=[...named.values()].filter(t=>t.ok);

if(zeroRanks.length)throw Error('unfixed simultaneous axial rows');
const cases=[['twoOldEqualities',finite],['oneOldEquality',nonzeros],['twoReciprocalEqualities',swap12]],result={};
for(const [label,targets] of cases){
 const tested=targets.map(c=>({p:c.p,sets:c.sets,roots:allRootBoxes(c.p.split(',').map(BigInt)).map(box=>verifyCandidateAt(c,12,box))}));
 if(tested.some(c=>c.roots.some(r=>r.unresolved.length)))throw Error('unresolved rank-12 cell');
 result[label]={polynomialCount:tested.length,rootCount:tested.reduce((n,c)=>n+c.roots.length,0),
   maximumDepth:Math.max(...tested.flatMap(c=>c.roots.map(r=>r.deepest))),tested};
}
console.log(JSON.stringify(result));
