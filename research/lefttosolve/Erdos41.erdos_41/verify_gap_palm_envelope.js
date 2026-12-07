// node verify_gap_palm_envelope.js
"use strict";
const assert = require("node:assert/strict");
function isB3(a) {
 const s=new Set();
 for(let i=0;i<a.length;i++) for(let j=i;j<a.length;j++)
  for(let k=j;k<a.length;k++) {
   const x=a[i]+a[j]+a[k]; if(s.has(x)) return false; s.add(x);
  }
 return true;
}
function validate(row) {
 assert(isB3(row));
 const A=row.map(x=>x-Math.min(...row)), n=A.length,L=Math.max(...A), gaps=new Set();
 for(const a of A) for(const b of A) if(a!==b) gaps.add(a-b);
 assert.equal(gaps.size,n*(n-1));
 const codegrees=new Map();
 for(const u of gaps) for(const v of gaps) codegrees.set(u-v,1+(codegrees.get(u-v)||0));
 let far=0,aliases=0,maximumNongap=0,positiveDisplacements=0;
 for(const [d,r] of codegrees) {
  if(d<=0)continue; positiveDisplacements++;
  if(gaps.has(d)) assert.equal(r,2*(n-2));
  else {
   assert(r*(2*L+d)<=4*L*n);
   maximumNongap=Math.max(maximumNongap,r);
   if(r>=2*n-4) aliases++;
  }
  if((n-2)*d>4*L) { assert.equal(r>=2*(n-2),gaps.has(d)); far++; }
 }
 return {sites:n,height:L,positiveDisplacements,far,aliases,maximumNongap,R1:codegrees.get(1)||0};
}
function fieldChart(p) {
 const mod=x=>(x%p+p)%p;
 let a,b;
 outer: for(a=0;a<p;a++) for(b=1;b<p;b++) {
  let root=false;for(let x=0;x<p;x++) root ||= mod(x*x*x+a*x+b)===0;
  if(!root)break outer;
 }
 const size=p**3, order=size-1, encode=(x,y,z)=>mod(x)+p*mod(y)+p*p*mod(z);
 const dec=x=>[x%p,Math.floor(x/p)%p,Math.floor(x/(p*p))];
 function mul(x,y) {
  const u=dec(x),v=dec(y),z=[0,0,0,0,0];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)z[i+j]+=u[i]*v[j];
  for(let k=4;k>=3;k--) {z[k-2]-=a*z[k]; z[k-3]-=b*z[k];}
  return encode(z[0],z[1],z[2]);
 }
 function pow(x,e) {let v=1;while(e){if(e%2)v=mul(v,x);x=mul(x,x);e=Math.floor(e/2);}return v;}
 const factors=[];let t=order;
 for(let f=2;f*f<=t;f++) if(t%f===0) {factors.push(f);while(t%f===0)t/=f;}
 if(t>1)factors.push(t);
 let g=2;while(factors.some(f=>pow(g,order/f)===1))g++;
 const log=new Int32Array(size);let x=1;
 for(let j=0;j<order;j++){log[x]=j;x=mul(x,g);}
 const sites=Array.from({length:p},(_,j)=>log[p+j]);
 return {p,polynomial:[b,a,0,1],generator:g,...validate(sites)};
}
function checkColors(A) {
 const n=A.length, K=4, color=A.map((_,i)=>Math.floor(K*i/n));
 const chosen=Array.from({length:K},(_,i)=>color.filter(x=>x===i).length);
 const edges=[],co=new Map();
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)edges.push([A[i]-A[j],color[i],color[j],i,j]);
 for(const [u,i,j] of edges)for(const [v,k,l] of edges) {
  const key=[u-v,i,j,k,l].join("/");co.set(key,1+(co.get(key)||0));
 }
 let checks=0;
 for(const [d,b,a] of edges)for(let i=0;i<K;i++)for(let j=0;j<K;j++)for(let k=0;k<K;k++)for(let l=0;l<K;l++){
  const free=t=>chosen[t]-(t===a)-(t===b);
  const predict=(i===b&&k===a&&j===l?free(j):0)+(j===a&&l===b&&i===k?free(i):0);
  assert.equal(co.get([d,i,j,k,l].join("/"))||0,predict);checks++;
 }
 return {sites:n,cohorts:chosen,checks};
}
let rows=0,totalShifts=0,far=0;
function traverse(prefix,start) {
 if(prefix.length>=3) {const z=validate(prefix);rows++;totalShifts+=z.positiveDisplacements;far+=z.far;}
 for(let x=start;x<=24;x++){const a=prefix.concat(x);if(isB3(a))traverse(a,x+1);}
}
traverse([0],1);
const antipodal=validate([4160,188800,16577,213441,21058,221826,37187,209411,12548,204932]);
assert.equal(antipodal.R1,2*(antipodal.sites-2));
const strong=validate([0,3,8,26,43,107,161,267,568]);
// Each quartic chart outcome replays integer exact overlaps, without assuming equidistribution.
console.log(JSON.stringify({normalized_hereditary_interval:[0,24],rows,totalShifts,far,antipodal,
  small_prefix:strong,colored:checkColors([0,4,7,27,32,93,137,212,355,500,667,864]),bose_charts:[5,7,11,13,17,19,23].map(fieldChart)},null,2));

