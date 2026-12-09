/* Exact power-basis arithmetic for the publicly archived eight-site pin spectra. */
'use strict';
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b];}return a;}
function rational(s){const [a,b='1']=String(s).split('/');return [BigInt(a),BigInt(b)];}
function clear(Q){const v=Q.map(rational),den=v.reduce((d,[_,b])=>d/gcd(d,b)*b,1n);return {p:v.map(([a,b])=>a*(den/b)),den};}
function field(f){
 const p=clear(f||[0,1]).p,d=p.length-1;
 function el(a,b=1n){a=Array.from({length:d},(_,i)=>a[i]||0n);if(!b)throw Error('zero denominator');let g=a.reduce(gcd,b);if(b<0n)g=-g;return [...a.map(v=>v/g),b/g];}
 const r=a=>{const t=clear(Array.isArray(a)?a:[a]);return el(t.p,t.den);},zero=r(0),one=r(1),is0=v=>v.slice(0,d).every(x=>!x),key=x=>x.join(),eq=(a,b)=>a.every((v,i)=>v===b[i]),neg=a=>[...a.slice(0,d).map(v=>-v),a[d]];
 const add=(a,b)=>el(a.slice(0,d).map((v,i)=>v*b[d]+b[i]*a[d]),a[d]*b[d]),sub=(a,b)=>add(a,neg(b)),sc=(a,k)=>el(a.slice(0,d).map(v=>v*BigInt(k)),a[d]);
 function mul(a,b){
  let q=Array(2*d-1).fill(0n),h=a[d]*b[d];for(let i=0;i<d;i++)for(let j=0;j<d;j++)q[i+j]+=a[i]*b[j];
  for(let j=q.length-1;j>=d;j--)if(q[j]){const t=q[j];if(p[d]!==1n){q=q.map(x=>x*p[d]);h*=p[d];}for(let i=0;i<=d;i++)q[i+j-d]-=t*p[i];}
  return el(q,h);
 }
 function inv(a){
  const cols=Array.from({length:d},(_,i)=>mul(a,el(Array.from({length:d},(_,j)=>i===j?1n:0n))));
  const den=cols.reduce((u,v)=>u/gcd(u,v[d])*v[d],1n),M=Array.from({length:d},(_,i)=>[...cols.map(v=>v[i]*den/v[d]),i===0?den:0n]);
  for(let j=0;j<d;j++){const i=M.findIndex((v,k)=>k>=j&&v[j]);if(i<0)throw Error('noninvertible field element');[M[j],M[i]]=[M[i],M[j]];
   for(let k=0;k<d;k++)if(k!==j&&M[k][j]){const h=M[k][j],u=M[j][j],t=M[k].map((x,l)=>x*u-h*M[j][l]),g=t.reduce(gcd,0n)||1n;M[k]=t.map(x=>x/g);}
  }
  const den2=M.reduce((u,v,i)=>u/gcd(u,v[i])*v[i],1n);return el(M.map((v,i)=>v[d]*(den2/v[i])),den2);
 }
 const sq=a=>mul(a,a),div=(a,b)=>mul(a,inv(b));return {p,d,el,r,zero,one,add,sub,sc,neg,mul,div,inv,sq,is0,key,eq};
}
module.exports={gcd,rational,clear,field};
