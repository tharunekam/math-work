"use strict";

function zero(n) { return Array.from({length:n},()=>Array(n).fill(0n)); }
function identity(n) { const A=zero(n); for(let i=0;i<n;++i) A[i][i]=1n; return A; }
function transpose(A) { return A.map((_,i)=>A.map(row=>row[i])); }
function matmul(A,B) { return A.map(row=>B[0].map((_,j)=>row.reduce((t,v,i)=>t+v*B[i][j],0n))); }
function abs(a) { return a<0n?-a:a; }
function gcd(a,b) { a=abs(a); b=abs(b); while(b){[a,b]=[b,a%b];} return a; }
function insist(p) { if(!p) throw Error("invalid certificate"); }

function smith(A) {
  const n=A.length, B=A.map(x=>x.slice()), V=identity(n), W=identity(n);
  function swapcol(i,j) {
    for(const T of [B,V]) for(const row of T) [row[i],row[j]]=[row[j],row[i]];
    [W[i],W[j]]=[W[j],W[i]];
  }
  function addrow(dst,src,q) {
    for(let j=0;j<n;++j) B[dst][j]+=q*B[src][j];
  }
  function addcol(dst,src,q) {
    for(const T of [B,V]) for(const row of T) row[dst]+=q*row[src];
    for(let i=0;i<n;++i) W[src][i]-=q*W[dst][i];
  }
  for(let k=0;k<n;++k){
    let pos=null;
    for(let i=k;i<n;++i) for(let j=k;j<n;++j)
      if(B[i][j]&&(!pos||abs(B[i][j])<abs(B[pos[0]][pos[1]]))) pos=[i,j];
    if(!pos) break;
    [B[k],B[pos[0]]]=[B[pos[0]],B[k]]; swapcol(k,pos[1]);
    for(;;){
      let i=k+1; while(i<n&&!B[i][k]) ++i;
      if(i<n){
        addrow(i,k,-(B[i][k]/B[k][k]));
        if(B[i][k]) [B[k],B[i]]=[B[i],B[k]];
        continue;
      }
      let j=k+1; while(j<n&&!B[k][j]) ++j;
      if(j<n){
        addcol(j,k,-(B[k][j]/B[k][k]));
        if(B[k][j]) swapcol(k,j);
        continue;
      }
      let row=-1;
      for(let a=k+1;a<n;++a) for(let b=k+1;b<n;++b)
        if(B[a][b]%B[k][k]) row=a;
      if(row<0) break;
      addrow(k,row,1n);
    }
  }
  const factors=B.map((row,i)=>abs(row[i]));
  for(let i=1;i<n;++i) insist(factors[i-1]===0n?factors[i]===0n:factors[i]%factors[i-1]===0n);
  insist(matmul(V,W).every((row,i)=>row.every((v,j)=>v===BigInt(i===j))));
  return {V,W,factors};
}

function minors(A){
  const n=A.length;
  let g1=0n,g2=0n;
  for(const row of A) for(const a of row) g1=gcd(g1,a);
  const out=[g1];
  if(n>=2){
    for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)
      for(let k=0;k<n;++k)for(let l=k+1;l<n;++l)
        g2=gcd(g2,A[i][k]*A[j][l]-A[i][l]*A[j][k]);
    out.push(g2);
  }
  if(n===3){
    const [[a,b,c],[d,e,f],[g,h,i]]=A;
    out.push(abs(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)));
  }
  return out;
}

function audit(A,m){
  const {V,W,factors}=smith(A),b=factors.filter(x=>x%m!==0n).length;
  const ms=minors(A);
  let prod=1n;
  for(let i=0;i<ms.length;++i){prod*=factors[i];insist(prod===ms[i]);}
  const H=matmul(transpose(V),matmul(A,V));
  const cut=H.map((row,i)=>row.map((x,j)=>i<b&&j<b?x:0n));
  const C=matmul(transpose(W),matmul(cut,W));
  insist(C.every((row,i)=>row.every((v,j)=>v===C[j][i]&&(v-A[i][j])%m===0n)));
  insist(minors(C).filter(x=>x!==0n).length===b);
  return b;
}

function census(m,n) {
  const upper=[];
  for(let i=0;i<n;++i)for(let j=i;j<n;++j)upper.push([i,j]);
  const counts=Array(n+1).fill(0),bound=m**upper.length;
  for(let mask=0;mask<bound;++mask){
    let code=mask;
    const A=zero(n);
    for(const [i,j] of upper){A[i][j]=A[j][i]=BigInt(code%m);code=Math.floor(code/m);}
    ++counts[audit(A,BigInt(m))];
  }
  return {m,n,matrices:bound,histogram:counts};
}

function pc(x){let n=0;for(;x;x>>>=1)n+=x&1;return n;}
function choose(n,k){let v=1;for(let i=1;i<=k;++i)v=v*(n-i+1)/i;return v;}
function graded(s,h){
  const family=[];
  for(let t=1;t<(1<<s);++t)if(pc(t)<=h)family.push(t);
  let coefficientChecks=0;
  for(const x of family)for(const y of family){
    const z=pc(x&y);
    let value=0;
    for(let j=1;j<=z;++j) value+=(-2)**(j-1)*choose(z,j);
    insist(value===(z%2)); ++coefficientChecks;
  }
  let width=0;for(let j=1;j<=Math.min(s,h);++j)width+=choose(s,j);
  insist(width===family.length);
  return {s,h,graphVertices:2*width,forcedDisjointWidth:width,coefficientChecks};
}

const cases=[[2,3],[3,3],[4,3],[6,3],[8,2],[9,2],[10,2],[12,2]].map(c=>census(...c));
const parity=[];
for(let s=1;s<=8;++s)for(let h=1;h<=s;++h)parity.push(graded(s,h));
console.log(JSON.stringify({cases,exhaustiveSymmetricInputs:cases.reduce((a,b)=>a+b.matrices,0),parity,
  parityEntries:parity.reduce((a,b)=>a+b.coefficientChecks,0)},null,2));
