'use strict';
const {S,int,plus,neg,minus,times,frac,twice,over,radical}=require('../six-higher-model-nine-real-census.js');
const {zmul,zbar,square,divide,dist}=require('../six-higher-model-one-real-intervals.js');
const sub=(p,q)=>p.map((x,i)=>minus(x,q[i])),dot=(p,q)=>plus(times(p[0],q[0]),times(p[1],q[1])),scale=(p,t)=>p.map(x=>times(x,t)),det=(p,q)=>minus(times(p[0],q[1]),times(p[1],q[0]));
const div=(p,q)=>q[0]>0n?divide(p,q):q[1]<0n?neg(divide(p,neg(q))):null,meet=(a,b)=>[a[0]>b[0]?a[0]:b[0],a[1]<b[1]?a[1]:b[1]],ok=f=>f[0]<=f[1],uniform=[0n,36n*S];
function coloring(pts,K,axes){
 let max=0;const events=[...new Set(pts.map(p=>p.f[0]))],edges=new Map();
 for(const t of events){
  const ids=pts.map((_,i)=>i).filter(i=>pts[i].f[0]<=t&&t<=pts[i].f[1]);
  const cap=ids.filter(i=>!pts[i].axis).length+axes.reduce((n,j)=>n+Math.min(4,ids.filter(i=>pts[i].axis===j).length),0);
  if(cap<=max)continue;
  const g=new Map(ids.map(i=>[i,[]]));
  for(const i of ids)for(const j of ids){if(j>=i)continue;const key=i+','+j;let yes=edges.get(key);
   if(yes===undefined){const d=dist(pts[i].p,pts[j].p);yes=d[1]>0n&&(K.some(v=>over(d,v))||over(d,meet(pts[i].f,pts[j].f)));edges.set(key,yes);}
   if(yes){g.get(i).push(j);g.get(j).push(i);}
  }
  const col=new Map();let colors=0;for(const i of ids.sort((i,j)=>g.get(j).length-g.get(i).length)){const blocked=new Set(g.get(i).map(j=>col.get(j)));let c=0;while(blocked.has(c))c++;col.set(i,c);colors=Math.max(colors,c+1);}
  max=Math.max(max,Math.min(cap,colors));
 }return max;
}
function geometry(model,T){
 const ca=frac(T,2n),si=radical(minus(int(1),square(ca))),U=[ca,si],O=[int(1),int(0)],N=p=>p.map(neg),U2=zmul(U,U);
 const root=[radical(frac(plus(int(1),ca),2n)),radical(frac(minus(int(1),ca),2n))],axes=model===0?[root]:[root,[neg(root[1]),root[0]]],base=model===0?[zbar(U),O,U,U2]:[O,U,N(O),N(U)];
 return function(V,bank,indices){
  const pts=[],pins=[...base,V],K=model===0?[dist(base[0],base[1]),dist(base[0],base[2]),dist(base[0],base[3]),dist(O,V),dist(U,V),dist(U2,V),dist(zbar(U),V)]:[dist(O,U),dist(O,N(U)),int(4),dist(O,V),dist(U,V),dist(N(U),V),dist(N(O),V)];
  // Match the model's signed exponents exactly, independently of the array order of physical pins.
  function addCandidate(p,forced,known,axis=0){const d=pins.map(q=>dist(p,q));let F=uniform;
   for(const [i,k]of known)if(!over(d[i],K[k]))return;
   for(const i of forced)F=meet(F,d[i]);for(const v of d)if(!K.some(z=>over(v,z)))F=meet(F,v);
   if(ok(F))pts.push({p,f:F,axis});
  }
  for(const id of indices){const word=bank.records[id].word,{used,miss,ds}=word,i=used[0],j=used[1],a=sub(pins[j],pins[i]),d=frac(minus(K[ds[0]],K[ds[1]]),2n);
   const b=used.length===3?sub(pins[used[2]],pins[i]):sub(pins[miss[1]],pins[miss[0]]);
   const e=used.length===3?frac(minus(K[ds[0]],K[ds[2]]),2n):int(0),C=det(a,b);
   const x=div(minus(times(d,b[1]),times(e,a[1])),C),y=div(minus(times(a[0],e),times(b[0],d)),C);
   if(!x||!y)return {unresolved:'singular core chord'};
   const forced=miss.length===2||miss[0]!==3?miss:[];addCandidate([x,y],forced,used.map((v,k)=>[v,ds[k]]));
  }
  const head=coloring(pts,K,[]);if(head+4*axes.length<12)return {upper:head+4*axes.length,head};
  // A noncentral axial site has exactly three distinct spokes from the two core projection
  // levels and the fifth pin. Any two known levels determine its signed projection.
  const off=pts.length;
  for(let k=0;k<axes.length;k++){
   const ax=axes[k],ab=model===0?[0,1]:k===0?[0,2]:[0,2],groups=[...ab,4];
   for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
    const a=groups[i],b=groups[j],D=twice(dot(ax,sub(pins[b],pins[a])));
    for(let h=0;h<7;h++)for(let l=0;l<7;l++)if(h!==l){const t=div(minus(K[h],K[l]),D);if(!t)return {unresolved:'axial projections collide'};const missing=[0,1,2].filter(x=>x!==i&&x!==j)[0];const forced=j===1?[]:[groups[missing]];
     addCandidate(scale(ax,t),forced,[[a,h],[b,l]],k+1);}
   }
  }
  // Count the optional center separately; when both axes are present it lies on both.
  const extras=coloring(pts,K,axes.map((_,k)=>k+1));
  return {upper:Math.min(head+4*axes.length,extras+1),head,off,axisCandidates:pts.length-off};
 };
}
module.exports={geometry,coloring};