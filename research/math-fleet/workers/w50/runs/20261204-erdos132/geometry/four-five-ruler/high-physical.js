'use strict';
const F=require('./high-projection.js'),Z=require('../symmetric-ruler/high-symbolic.js'),{realField}=require('../symmetric-ruler/high-real-sections.js');
const {int,plus,neg,minus,times,over,radical}=require('../six-higher-model-nine-real-census.js'),{square,divide,dist}=require('../six-higher-model-one-real-intervals.js');
const nil=v=>v[0]<=0n&&v[1]>=0n,ratio=(a,b)=>b[0]>0n?divide(a,b):neg(divide(a,neg(b)));
function sections(B,root){
 const R=realField(root),{poly,zero}=R,{K,rows,polys}=B,z=polys.map(zero),ps=[],free=[],cache=new Map();
 for(const {w,g,l,det} of rows){
  if(!z[det])continue;const A=!z[g[1]]?g:l;if(z[A[1]]){if(z[g[0]]&&z[l[0]])free.push(w);continue;}
  const id=A.join();let v=cache.get(id);if(v===null)continue;
  if(!v){const m=Z.neg(polys[A[0]]),d=polys[A[1]],u=ratio(poly(m),poly(d));
   v=ps.find(k=>over(k.u,u)&&zero(Z.sub(Z.mul(k.m,d),Z.mul(m,k.d))));
   if(!v){const L=K.map(([c,a])=>plus(poly(c),times(poly(a),u)));if(L.some(q=>q[1]<=0n)){cache.set(id,null);continue;}
    const E=K.map(([c,a])=>Z.add(Z.mul(c,d),Z.mul(a,m)));
    if(E.some(zero)||E.some((p,j)=>L.slice(0,j).some((v,k)=>over(v,L[j])&&zero(Z.sub(p,E[k]))))){cache.set(id,null);continue;}
    v={m,d,u,L,E,w:[]};ps.push(v);}cache.set(id,v);}
  v.w.push(w);
 }
 return {R,free,count:ps.length,rich:ps.filter(s=>s.w.length+free.length>=7)};
}
function grade(s,A){
 const R=A.R,{L,E}=s,d=R.poly(F.d),dh=R.poly(F.h),sites=[],pairs=new Set();
 for(const [a,b]of [...s.w,...A.free]){const k=[a,b].join();if(pairs.has(k))continue;pairs.add(k);
  const x=divide(minus(minus(L[a],L[b]),dh),plus(d,d)),h=minus(L[b],square(x));if(h[1]<=0n)continue;
  if(nil(h)){const X=Z.sub(Z.sub(E[a],E[b]),Z.mul(F.h,s.d));
   const H=Z.sub(Z.scale(Z.mul(Z.mul(F.h,s.d),E[b]),4),Z.sq(X));
   if(R.zero(H))continue;}
  const y=radical(h);if(y)sites.push([x,y],[x,neg(y)]);
 }
 if(sites.length<13)return {n:sites.length,hit:false};const adj=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const D=dist(sites[i],sites[j]);adj[i][j]=L.some(q=>over(q,D));}
 function visit(v,n){if(n>=13)return true;for(let j=0;j<v.length&&n+v.length-j>=13;j++)if(visit(v.slice(j+1).filter(k=>adj[k][v[j]]),n+1))return true;return false;}
 return {n:sites.length,hit:visit(sites.map((_,i)=>i),0)};
}
function batch(i,steps){const B=F.raw(F.charts()[i]),stats={positive:0,seven:0,maximumFree:0,maximumPhysical:0},unrestricted=[],hits=[];
 for(const [j,r]of steps.roots.entries()){const A=sections(B,r);stats.positive+=A.count;stats.seven+=A.rich.length;stats.maximumFree=Math.max(stats.maximumFree,A.free.length);
  if(A.free.length>=7)unrestricted.push({j,w:A.free});
  for(const s of A.rich){const v=grade(s,A);stats.maximumPhysical=Math.max(v.n,stats.maximumPhysical);if(v.hit)hits.push({j,m:s.m.map(String),d:s.d.map(String),L:s.L.map(a=>a.map(String)),n:v.n});}
 }
 return {i,roots:steps.roots.length,stats,unrestricted,hits};
}
module.exports={sections,grade,batch};