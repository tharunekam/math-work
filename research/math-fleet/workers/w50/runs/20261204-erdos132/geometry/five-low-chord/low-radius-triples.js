'use strict';
const {groundOfLowBank}=require('./low-seed-positions.js');
function lowRadiusTriples(order,gap,B,extend) {
 const G=groundOfLowBank(B),E=order===6?extend(G,G.C(3),B.A):G,lift=order===6?E.lift:x=>x,{O,I,C,add,sub,mul,sign}=E,k=lift(B.K.k);
 // Use a common denominator three for twelve directions; it is also harmless for fourteen.
 const den=C(3),p=B.K.pins.map(z=>z.map(a=>mul(den,lift(a)))),rays=[];
 if(order===6){const R=[G.O,G.I],v0=[C(6),O],v1=[mul(C(3),R),R];rays.push(v0,v1);for(let j=2;j<12;j++)rays.push(rays[j-1].map((x,i)=>sub(mul(R,x),rays[j-2][i])));}
 else{const u=[0n,1n,0n],X=[B.K.C(2),u],Y=[B.K.O,B.K.I];for(let j=2;j<7;j++){X.push(sub(mul(u,X[j-1]),X[j-2]));Y.push(sub(mul(u,Y[j-1]),Y[j-2]));}
  for(let j=0;j<14;j++){const idx=(4*j)%7,z=j%2?C(-3):C(3);rays.push([mul(z,X[idx]),mul(z,Y[idx])]);}}
 const dot=(a,b)=>add(mul(a[0],b[0]),mul(k,mul(a[1],b[1]))),eq=(a,b)=>!sign(sub(a,b)),distinct=a=>a.filter((v,i)=>!a.slice(0,i).some(h=>eq(v,h)));
 const N=C(36);if(rays.some(r=>!eq(dot(r,r),N)))throw Error('incorrect common radius');
 const eligible=rays.map((r,j)=>({j,r,proj:distinct(p.map(q=>dot(r,q)))})).filter(q=>q.proj.length===3);
 const old=B.old.map(a=>mul(C(9),lift(a))),cases=[];
 for(let i=0;i<eligible.length;i++)for(let j=0;j<i;j++)for(let l=0;l<j;l++){
  const dirs=[eligible[l],eligible[j],eligible[i]],proj=distinct(dirs.flatMap(q=>q.proj)),ch=distinct(dirs.flatMap((a,h)=>dirs.slice(0,h).map(b=>sub(C(72),mul(C(2),dot(a.r,b.r))))));
  const labels=[...old.map(a=>[a,O,O]),...proj.map(v=>[N,mul(C(-2),v),N]),...ch.map(a=>[O,O,a])];
  cases.push({ids:dirs.map(v=>v.j),directions:dirs.map(q=>q.r),labels,projections:proj.length,chords:ch.length});
 }
 return {E,lift,den,rays,eligible,cases};
}
module.exports={lowRadiusTriples};
