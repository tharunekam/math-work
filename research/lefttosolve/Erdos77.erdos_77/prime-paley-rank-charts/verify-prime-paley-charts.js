'use strict';
const assert = require('node:assert/strict');

const isPrime = n => n>=2 && !Array.from({length:Math.floor(Math.sqrt(n))-1},(_,i)=>i+2)
  .some(d=>n%d===0);
function certificate(p,s) {
  const e=(p-1)/2,h=s+1,n=e-s;
  const mod=x=>((x%p)+p)%p;
  const inv=Array(p).fill(0);inv[1]=1;
  for(let x=2;x<p;x++)inv[x]=mod(-Math.floor(p/x)*inv[p%x]);
  const beta=[];
  let binomial=1;
  for(let j=0;j<=e;j++) {
    beta.push(mod(2*(j%2?-1:1)*inv[binomial]));
    binomial=mod(binomial*(e-j)*inv[j+1]);
  }
  for(let j=0;j<e;j++)
    assert.equal(mod(beta[j+1]-beta[j]),mod(beta[j]*inv[2*j+1]));
  function rank(matrix,cols) {
    let r=0;
    for(let j=0;j<cols&&r<matrix.length;j++) {
      let a=r;while(a<matrix.length&&!matrix[a][j])a++;
      if(a===matrix.length)continue;
      [matrix[r],matrix[a]]=[matrix[a],matrix[r]];
      const u=inv[matrix[r][j]];
      for(let i=r+1;i<matrix.length;i++) {
        const z=mod(u*matrix[i][j]);
        if(z)for(let k=j;k<cols;k++)matrix[i][k]=mod(matrix[i][k]-z*matrix[r][k]);
      }
      r++;
    }
    return r;
  }
  let columns=0,minSlack=p;
  for(let k=0;k<=2*h;k++) {
    const j=e-k;
    const positions=[],terms=[];
    for(let a=0;a<n;a++)if(a<=j-a && j-a<n)positions.push(a);
    for(let i=0;i<=h;i++)if(i<=k-i&&k-i<=h)terms.push([i,k-i]);
    const value=(a,i,l)=>mod(beta[a+i]+(i===l?0:beta[a+l]));
    const matrix=positions.slice(1).map(a=>terms.map(([i,l])=>
      mod(value(a,i,l)-value(positions[0],i,l))));
    assert.equal(rank(matrix,terms.length),terms.length);
    columns+=terms.length;
    const L=Math.max(0,h-k),U=e-k-L,D=Math.min(k,2*h-k);
    minSlack=Math.min(minSlack,U-L-(D+1));
    assert.ok(U-L>D);
    // The rational functions used in the proof have no pole on these samples.
    const first=Math.max(0,k-h);
    for(let a=L;a<U;a++)for(let t=0;t<D;t++)
      assert.notEqual(mod(2*(a+first+t)+3),0);
  }
  assert.equal(columns,(s+2)*(s+3)/2);
  return {columns,minSlack};
}
const rows=[];
for(let p=5;p<210;p+=4) if(isPrime(p)) {
  const ss=[];
  for(let s=0;4*s+9<=p;s++) ss.push(certificate(p,s));
  if(ss.length)rows.push({p,smallestS:0,largestS:ss.length-1,
    fullColumnRanks:ss.length,largestQuadraticBlockTotal:ss.at(-1).columns,
    minimumPolynomialSampleSlack:Math.min(...ss.map(v=>v.minSlack))});
}
const n=rows.reduce((v,row)=>v+row.fullColumnRanks,0);
assert.equal(n,480);
console.log(JSON.stringify({condition:'p prime, p = 1 (mod 4), p >= 4s+9',
  primeAndSupportSizePairs:n,largestPrime:rows.at(-1).p,rows},null,2));
