'use strict';
const {anchor,observerRows,echelon,slice,saturate}=require('./moving-spectrum-slices.cjs');
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const {rationalFactors}=require('./heptagon-integer-factors.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {fullOld}=require('./seven-core-exchange-eight-fields.cjs');
const {prepare}=require('./singleton-octad-next-point.cjs');
function movingObserver(word,small,octads,first=0,last=7,depthMax=8){
 const state=anchor(word),base=state.cell,q=state.q,n=state.A.length,g=prepare(n,small,octads),constraints=g.compile(state.A);
 const origin=Array.from({length:n},(_,i)=>i),order=origin.slice(),steps=Array.from({length:n+1},()=>[]);for(const t of constraints)steps[1+Math.max(...t.P.map(i=>order.indexOf(i)))].push(t);
 const cache=new Map(),spectra=new Map(),result={word,first,last,order,base:[base.source,base.target],nodes:Array(n+1).fill(0),leaves:{},finite:[],generic:[],unprocessed:[]};
 const inc=k=>result.leaves[k]=(result.leaves[k]||0)+1,spokes=[];
 function evaluate(R){
  const B=echelon(R,base.source).filter(Boolean),key=B.map(r=>r.join(',')).join(';');if(cache.has(key))return cache.get(key);const out={};
  if(!B.length){out.open=true;cache.set(key,out);return out;}
  const cell=saturate(slice(base,B)).cell;
  if(!cell.source||!cell.target)out.empty=true;else if(cell.source!==cell.target)out.open=true;else{
   try{const T=alg.projectiveAlgebra(cell);if(!T.rank)out.empty=true;else{const sp=alg.spectralRecord(alg.normalizeByLargest(T)),tag=JSON.stringify([sp.f,sp.polys]);
    if(!spectra.has(tag)){const fs=rationalFactors(pp.squarefree(sp.f.map(BigInt)));const grades=fs.map(p=>{const f=p.map(String);return {f,...fullOld(word,reducePalette(f,sp.polys),small)};});const i=result.finite.length;spectra.set(tag,i);result.finite.push({rank:T.rank,polynomial:sp.f,grades});}
    out.finite=spectra.get(tag);
   }}catch(e){out.open=true;out.reason=e.message;}
  }cache.set(key,out);return out;
 }
 function go(h){result.nodes[h]++;
  for(const t of steps[h]){let z=0;for(const i of t.P)z=7*z+spokes[order.indexOf(i)];if(!g.ok(t,z)){inc('restricted-catalogues');return;}}
  if(h>=3){const R=observerRows(state,order.slice(0,h),spokes),r=evaluate(R);if(r.empty){inc('zero-cubic-fiber');return;}if(r.finite!==undefined){inc('finite-fiber');return;}
   if(h===n){result.generic.push(spokes.join(''));inc('unresolved-old-spoke-profile');return;}
   if(h===depthMax){result.unprocessed.push(spokes.join(''));return;}
  }
  const lo=h?0:first,hi=h?q:last;for(let j=lo;j<hi;j++){spokes.push(j);go(h+1);spokes.pop();}
 }go(0);return result;
}
module.exports={movingObserver};
