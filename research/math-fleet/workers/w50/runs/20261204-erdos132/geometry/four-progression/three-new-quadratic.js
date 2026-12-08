'use strict';
const F=require('./three-new-seeds.js'),R=require('./three-new-rational.js');
function quadratic(P,branch){
 const [c,b,a]=P.map(BigInt),D=b*b-4n*a*c,sg=BigInt(branch);
 const lift=([u,v])=>[a*BigInt(u),BigInt(v)];
 const plus=([u,v],[w,z])=>[u+w,v+z],minus=([u,v],[w,z])=>[u-w,v-z],times=([u,v],[w,z])=>[u*w-a*c*v*z,u*z+v*w-b*v*z],scale=([u,v],k)=>[u*k,v*k],zero=([u,v])=>u===0n&&v===0n;
 function sign([u,v]){
  const A=2n*u-b*v,B=v*sg;const sn=x=>x>0n?1:x<0n?-1:0;
  if(!B)return sn(A);if(!A||sn(A)===sn(B))return sn(B);
  return A*A>B*B*D?sn(A):sn(B);
 }
 const label=k=>scale(lift(k),96n*a);
 function point(p){const x=lift(p.X),l=label(p.L[0]);return {x,l,h:minus(l,times(x,x))};}
 function grade(raw,ks){const k=ks.map(label);if(k.some(w=>sign(w)<=0))return false;
  const bank=raw.map(w=>point(w.p)).filter(v=>sign(v.h)>0).flatMap(p=>[1,-1].map(e=>({...p,e})));
  const graph=bank.map(()=>[]);for(let i=0;i<bank.length;i++)for(let j=0;j<i;j++){
   const A=bank[i],B=bank[j],base=minus(plus(A.l,B.l),scale(times(A.x,B.x),2n)),cross=scale(times(A.h,B.h),4n);
   const ok=k.some(v=>{const delta=minus(base,v);return sign(delta)===A.e*B.e&&zero(minus(times(delta,delta),cross));});
   graph[i][j]=graph[j][i]=ok?null:'forbidden';
  }
  return R.fits(graph,9,0);
 }
 return {grade,point,sign};
}
function gradeQuadratic(i){
 const s=F.seedCharts()[i],rows=R.physicalRows(s),supports=R.doubleSupports(s,rows),g=F.profiles(s,rows,null),bad=[];let embeddings=0,checks=0;
 for(const P of supports.quad)for(const branch of [-1,1]){
  const Q=quadratic(P,branch);if(Q.sign(Q.point({X:s.x,L:[s.s0]}).h)<=0)continue;embeddings++;
  for(const q of g.palettes){const K=[...g.K,...q.extra].map(k=>k.split(',').map(Number));checks++;
   if(Q.grade(R.gather(g,q),K))bad.push({P,branch,q});}
 }
 return {i,quadratic:supports.quad.length,embeddings,checks,bad};
}
module.exports={quadratic,gradeQuadratic};