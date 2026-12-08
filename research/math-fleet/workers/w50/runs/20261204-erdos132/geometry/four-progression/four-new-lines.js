'use strict';
const G=require('./four-new-charts.js');
const n0=(a,b=0)=>[a,b],ad=([a,b],[c,d])=>[a+c,b+d],su=([a,b],[c,d])=>[a-c,b-d],sm=(e,n)=>e.map(v=>v*n),key=e=>e.join(',');
const norm=(a,b)=>{const g=G.gcd(a,b)*Math.sign(b);return [a/g,b/g]};
function line(C){
 const piv=C.map(r=>r.findIndex((v,j)=>j>0&&v!==0)),free=[1,2,3].find(i=>!piv.includes(i)),D=C.reduce((s,r,i)=>s*r[piv[i]]/G.gcd(s,r[piv[i]]),1),X=[n0(D)];
 for(let i=1;i<=3;i++){if(i===free)X.push(n0(0,D));else{const r=C[piv.indexOf(i)];X.push(sm(n0(-r[0],-r[free]),D/r[i]));}}
 return {D,K:G.K.map(e=>e.reduce((s,a,j)=>ad(s,sm(X[j],a)),n0(0))),X,free};
}
function generic(C){
 const {D,K,X,free}=line(C),ids=new Set(K.map(key)),roots=new Map(),rows=[];
 function cuts(a,b){const e=su(a,b);if(e[1]){const f=norm(-e[0],e[1]);roots.set(key(f),f);}}
 for(let i=0;i<8;i++)for(let j=0;j<i;j++)cuts(K[i],K[j]);
 for(const a of K)for(const b of K){
  const x=ad(n0(D),su(a,b)),c=su(ad(a,n0(4*D)),sm(x,2)),d=su(ad(a,n0(9*D)),sm(x,3));
  for(const v of K){cuts(c,v);cuts(d,v);}
  if(ids.has(key(c))&&ids.has(key(d))){if([a,b,c,d].some(([u,v])=>!v&&u<=0))continue;
   if(!x[1]&&!a[1]&&4*D*a[0]-x[0]**2<=0)continue;
   rows.push({X:x,L:a});}
 }
 return {D,K,rows,roots:[...roots.values()],X,free};
}
function specialize(C,t){const g=generic(C),e=G.c(-t[0]);e[g.free]=t[1];return G.chart([...C,e]);}
module.exports={line,generic,specialize};