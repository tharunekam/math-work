'use strict';
// Symbolic comparison of the finite lattice leading coefficients and the signed minor pairing.
function f(n){return n===0?1n:BigInt(n)*f(n-1);}
function perm(M) {if(M.length===0)return 1n;return M[0].reduce((a,v,j)=>a+v*perm(M.slice(1).map(r=>r.filter((_,s)=>s!==j))),0n);}
function choose(n,k) {if(k===0)return [[]];if(k>n)return [];return [...choose(n-1,k),...choose(n-1,k-1).map(x=>[...x,n-1])];}
function poly(A,k) {
 const out=Array(k+1).fill(0n);
 for(const I of choose(A.length,k)) {
  let p=[1n];
  for(const i of I){const next=Array(p.length+1).fill(0n);for(let j=0;j<p.length;j++){next[j]+=A[i][0]*p[j];next[j+1]+=A[i][1]*p[j];}p=next;}
  for(let j=0;j<=k;j++)out[j]+=p[j];
 }
 return out;
}
function leading(g,degree) {
 let row=Array.from({length:degree+1},(_,m)=>g(BigInt(m)));
 for(let d=0;d<degree;d++)row=row.slice(1).map((x,i)=>x-row[i]);
 return row[0];
}
const L=[[1n,1n],[-1n,1n],[0n,-2n]],R=L.map(([a,b])=>[a,-b]);
const W=L.map(a=>R.map(b=>a[0]*b[0]+a[1]*b[1]));
const result=[];
for(let k=0;k<=3;k++) {
 const p=poly(L,k),q=poly(R,k),cl=choose(3,k),pair=cl.reduce((a,I)=>a+cl.reduce((b,J)=>b+perm(I.map(i=>J.map(j=>W[i][j]))),0n),0n);
 const direct=p.reduce((a,x,j)=>a+f(k-j)*f(j)*x*q[j],0n);
 const signed=leading(m=>{let v=0n;for(let j=0n;j<=m;j++)for(let l=0;l<=k;l++)v+=p[l]*q[l]*j**BigInt(k-l)*(m-j)**BigInt(l);return v;},k+1);
 const norm=leading(m=>{let v=0n;for(let j=0n;j<=m;j++)v+=(2n*j+6n*(m-j))**BigInt(k);return v;},k+1);
 let h=0n;for(let j=0;j<=k;j++)h+=2n**BigInt(j)*6n**BigInt(k-j);
 if(pair!==direct||direct!==signed||norm!==f(k)*h)throw Error('degree '+k);
 result.push({k,signedMinorSum:String(pair),latticeSigned:String(signed),latticeNorm:String(norm),completeHomogeneous:String(h)});
}
console.log(JSON.stringify(result));