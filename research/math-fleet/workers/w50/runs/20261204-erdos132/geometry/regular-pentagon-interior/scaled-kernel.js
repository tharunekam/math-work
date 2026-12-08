'use strict';
// Doubled Cartesian x coordinate and y/sin(2pi/5), with metric x²+(3+g)y²,
// g=2cos(2pi/5), g²=1-g. All stored coordinate denominators are rational integers.
function scaledPentagonKernel(){
 const Z=[0n,0n],one=[1n,0n],C=n=>[BigInt(n),0n],g=[0n,1n],k=[3n,1n];
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[0],a[1]-b[1]],times=(a,b)=>[a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]],sc=(a,b)=>a.map(x=>x*BigInt(b)),neg=a=>sc(a,-1),conj=a=>[a[0]-a[1],-a[1]],nz=a=>Boolean(a[0]||a[1]);
 const trim=p=>{while(p.length&&!nz(p.at(-1)))p.pop();return p;},add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>plus(p[i]||Z,q[i]||Z))),sub=(p,q)=>add(p,q.map(neg)),scale=(p,a)=>trim(p.map(q=>times(q,a))),mul=(p,q)=>{if(!p.length||!q.length)return [];const r=Array.from({length:p.length+q.length-1},()=>Z);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=plus(r[i+j],times(p[i],q[j]));return trim(r);};
 const v=minus(neg(one),g),X=[C(2),g,v,v,g],Y=[Z,one,g,neg(g),neg(one)];
 const h=[sc(minus(C(2),g),4),sc(minus(C(2),v),4)],K=[[h[0]],[h[1]],...[C(2),g,v].map(t=>[C(4),sc(t,-4),C(4)]),[Z,Z,h[0]],[Z,Z,h[1]]];
 function frame(i,j,l){
  const A=sc(minus(X[j],X[i]),2),B=sc(times(k,minus(Y[j],Y[i])),2),C1=sc(minus(X[l],X[i]),2),D=sc(times(k,minus(Y[l],Y[i])),2),det=minus(times(A,D),times(B,C1)),con=conj(det),n=times(det,con);if(n[1]||!n[0])throw Error('singular pentagonal frame');
  const den=n[0]<0n?-n[0]:n[0],b=n[0]<0n?neg(con):con;
  return {den,rec:(a,e,f)=>{const A1=sub(K[a],K[e]),A2=sub(K[a],K[f]);return [scale(sub(scale(A1,D),scale(A2,B)),b),scale(sub(scale(A2,A),scale(A1,C1)),b)];}};
 }
 function distance(p,q){const dx=sub(p[0],q[0]),dy=sub(p[1],q[1]);return add(mul(dx,dx),scale(mul(dy,dy),k));}
 function norm(p){if(!p.length)return [];return mul(p,p.map(conj)).map(a=>{if(a[1])throw Error('nonrational norm');return a[0];});}
 const pg=(t,s,d)=>[X[t],Y[t]].map(a=>s?trim([Z,sc(a,d)]):trim([sc(a,d)]));
 function descriptors(){const arr=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){const f=frame(i,j,l),d=f.den;for(let a=0;a<7;a++)for(let b=0;b<7;b++)for(let c=0;c<7;c++){
  const xy=f.rec(a,b,c),r=sub(distance(xy,pg(i,false,d)),scale(K[a],C(d*d)));arr.push({id:[i,j,l,a,b,c],xy,d,r});
 }}return arr;}
 return {Z,C,k,K,X,Y,plus,minus,times,conj,sub,add,scale,mul,distance,norm,pg,descriptors,frame};
}
module.exports={scaledPentagonKernel};
