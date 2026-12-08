'use strict';
const assert=require('node:assert/strict');
const range=n=>Array.from({length:n},(_,i)=>i);
const mod=(x,m)=>((x%m)+m)%m;
function power(x,n,m) {
  let r=1;
  for(;n;n=Math.floor(n/2),x=x*x%m)if(n%2)r=r*x%m;
  return r;
}
function gaussian(A,p) {
  const M=A.map(r=>r.slice());
  let h=0;
  for(let c=0;c<M[0].length && h<M.length;c++) {
    let i=h;while(i<M.length&&!M[i][c])i++;
    if(i===M.length)continue;
    [M[h],M[i]]=[M[i],M[h]];
    const u=power(M[h][c],p-2,p);
    for(i=h+1;i<M.length;i++) {
      const f=M[i][c]*u%p;
      if(f)for(let k=c;k<M[i].length;k++)M[i][k]=mod(M[i][k]-f*M[h][k],p);
    }
    h++;
  }
  return h;
}
function product(A,B,m) {
  return A.map(row=>B[0].map((_,j)=>mod(row.reduce((s,x,i)=>s+x*B[i][j],0),m)));
}
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
function unitAndFirst(A,p) {
  const M=A.map(r=>r.slice()), m=p*p,n=M.length;
  let k=0;
  for(;k<n;k++) {
    let i=k,j=k;
    while(i<n) {
      j=k;while(j<n && M[i][j]%p===0)j++;
      if(j<n)break;i++;
    }
    if(i===n)break;
    [M[k],M[i]]=[M[i],M[k]];
    for(const row of M)[row[j],row[k]]=[row[k],row[j]];
    const inv=power(M[k][k],p*(p-1)-1,m);
    for(let i=k+1;i<n;i++) {
      const f=M[i][k]*inv%m;
      if(f)for(let j=k+1;j<n;j++)M[i][j]=mod(M[i][j]-f*M[k][j],m);
    }
  }
  const tail=M.slice(k).map(r=>r.slice(k).map(v=>{assert.equal(v%p,0);return v/p;}));
  return [k,tail.length?gaussian(tail,p):0];
}
let rng=0x17f005;
function next(){rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng;}
const results=[];
for(const p of [5,13,17,29,37,41,53,61,73,89,97]) {
  const a=(p-1)/2,b=a+1,p2=p*p,V=range(p),half=(p2+1)/2;
  const squares=new Set(V.slice(1).map(x=>x*x%p));
  const B=V.map(i=>V.map(j=>Number(squares.has(mod(i-j,p)))+half*Number(i===j)));
  const B0=B.map(r=>r.map(x=>x%p));
  const K=V.map(i=>range(a).map(j=>power(power(i,p,p2),j,p2)));
  const G=product(product(tr(K),B,p2),K,p2).map(r=>r.map(x=>{assert.equal(x%p,0);return x/p;}));
  let c=1;const beta=[];
  for(let j=0;j<=a;j++) {
    beta.push(mod(2*(j%2?-1:1)*power(c,p-2,p),p));
    c=mod(c*(a-j)*power(j+1,p-2,p),p);
  }
  for(let i=0;i<a;i++)for(let j=0;j<a;j++)
    assert.equal(G[i][j],i+j===a?mod(beta[i]*power(4,p-2,p),p):0);
  const displacement=range(a-1).map(i=>range(a-1).map(j=>mod(G[i+1][j]-G[i][j+1],p)));
  assert.equal(gaussian(displacement,p),a-2);
  let projectiveChecks=0,firstSmithChecks=0,minimumObserved=null;
  function projective(pairs) {
    const M=B0.map((r,i)=>r.map((x,j)=>mod(x*pairs[i][1]+(i===j?pairs[i][0]:0),p)));
    const s=pairs.filter(x=>x[0]!==0).length,rank=gaussian(M,p);
    if(s<=a)assert.equal(rank,b+s);else assert.ok(rank>=3*a/2);
    projectiveChecks++;
  }
  if(p===5) for(let idx=0;idx<(p+1)**p;idx++) {
    let v=idx;const xs=V.map(()=>{const z=v%(p+1);v=Math.floor(v/(p+1));return z===p?[1,0]:[z,1];});
    projective(xs);
  }
  if(p<=53)for(let sample=0;sample<38;sample++) {
    const s=sample%(p+1),order=V.slice();
    for(let i=p-1;i>0;i--){const j=next()%(i+1);[order[i],order[j]]=[order[j],order[i]];}
    const S=order.slice(0,s),where=new Map(S.map((x,j)=>[x,j]));
    const inverseChanges=S.map((_,j)=>j%3===0?p*(next()%p):1+next()%(p-1));
    projective(V.map(i=>where.has(i)?[1,inverseChanges[where.get(i)]%p]:[0,1]));
    const cols=V.map(i=>S.map(j=>Number(i===j)));
    const ext=B.map((row,i)=>{
      const cp=row.slice();
      if(!where.has(i))cp[i]=mod(cp[i]+p*(next()%p),p2);
      return cp.concat(cols[i]);
    }).concat(S.map((i,j)=>V.map(k=>Number(i===k)).concat(S.map((_,k)=>
      k===j?mod(-inverseChanges[j],p2):0))));
    const [r0,r1]=unitAndFirst(ext,p), lower=r0+r1-s;
    assert.ok(lower>=3*a/2);
    minimumObserved=minimumObserved===null?lower:Math.min(minimumObserved,lower);
    firstSmithChecks++;
  }
  results.push({p,realMinimum:b,rationalLowerBound:3*a/2,
    firstResidualDisplacementRank:a-2,projectiveChecks,firstSmithChecks,minimumObserved});
}
console.log(JSON.stringify({diagonal:'arbitrary, prescribed ordinary off-diagonal 0/1 values',
  primes:results,projectiveFieldControls:results.reduce((x,r)=>x+r.projectiveChecks,0),
  actualTwoDigitSmithControls:results.reduce((x,r)=>x+r.firstSmithChecks,0)},null,2));
