"use strict";
function check(ok,note){if(!ok)throw Error(note);}
const fact = n => {let s=1n;for(let i=2;i<=n;i++)s*=BigInt(i);return s;};
function radial(L){
 const n=Math.floor(L/2)+1;let row=Array(n).fill(0n);row[0]=1n;
 for(let k=0;k<=L;k++){
  check(row[0]===fact(k),"radial "+L+" "+k);
  row=row.map((x,i)=>BigInt(2*i+1)*x+BigInt(i)*(row[i-1]||0n)+BigInt(i+1)*(row[i+1]||0n));
  for(let a=0;a<=L;a++)for(let b=0;b<=L;b++)check(((a-b)%(L+1)===0)===(a===b),"phase");
 }
}
const zero=[0n,0n],one=[1n,0n],C=(a,b=0)=>[BigInt(a),BigInt(b)];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=a=>[a[0],-a[1]];
function permanent(mat){
 if(!mat.length)return one;
 return mat[0].reduce((s,x,j)=>add(s,mul(x,permanent(mat.slice(1).map(r=>r.filter((_,c)=>c!==j))))),zero);
}
function monomials(rows,n){
 let p=new Map([[Array(n).fill(0).join(","),one]]);
 for(const row of rows){
  const q=new Map();
  for(const [key,c] of p)for(let i=0;i<n;i++){
   const ix=key.split(",").map(Number);ix[i]++;
   const k=ix.join(",");q.set(k,add(q.get(k)||zero,mul(c,row[i])));
  }
  p=q;
 }
 return p;
}
function wick(ar,br,n){
 const p=monomials(ar,n),q=monomials(br,n);let inner=zero;
 for(const [k,x] of p){
  const m=k.split(",").map(Number).reduce((p,v)=>p*fact(v),1n);
  inner=add(inner,mul([m,0n],mul(x,conj(q.get(k)||zero))));
 }
 const cross=ar.map(a=>br.map(b=>a.reduce((s,x,j)=>add(s,mul(x,conj(b[j]))),zero)));
 const y=permanent(cross);
 check(y[0]===inner[0]&&y[1]===inner[1],"permanent vs monomials");
}
function trace(L){
 const lam=[2n,3n,5n];let h=Array(L+1).fill(0n);h[0]=1n;
 for(const v of lam)for(let k=1;k<=L;k++)h[k]+=v*h[k-1];
 for(let k=0;k<=L;k++){
  let t=0n;for(let a=0;a<=k;a++)for(let b=0;b<=k-a;b++){const c=k-a-b;
   const moment=fact(a)*fact(b)*fact(c),multi=fact(k)/moment;
   t+=multi*moment*2n**BigInt(a)*3n**BigInt(b)*5n**BigInt(c);
  }check(t===fact(k)*h[k],"trace");
 }
}
for(let l=1;l<=24;l++)radial(l);
const a=[[C(1),C(2,1),C(0,1)],[C(-2,1),C(1),C(2,2)],[C(1,-1),C(0),C(2)]];
const b=[[C(0,1),C(1,1),C(3)],[C(2),C(-1,2),C(1)]];
let tests=0;
for(let k=0;k<=6;k++)for(let s=0;s<9;s++){
 const ar=Array.from({length:k},(_,i)=>a[(i*i+s*i+s)%3]);
 const br=Array.from({length:k},(_,i)=>b[(i+s)%2]);
 wick(ar,br,3);tests++;
}
const A=[[C(1),C(0)],[C(0),C(1)]], B=[[C(0),C(1)],[C(1),C(0)]];
for(let k=1;k<=6;k++){
 wick(Array.from({length:k},(_,i)=>A[i%2]),Array.from({length:k},(_,i)=>B[i%2]),2);
 tests++;
}
trace(20);
console.log(JSON.stringify({maxRadialDegree:24,complexMixedTests:tests,maxMixedDegree:6,traceDegree:20}));
