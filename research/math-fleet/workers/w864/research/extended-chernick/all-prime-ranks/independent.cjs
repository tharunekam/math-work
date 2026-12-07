'use strict';
function independentReview(receipt) {
  let excluded=0,residueChecks=0,coefficientTests=0;
  for(const {rank,cases} of receipt.records) {
    const scale=rank<4?1n:2n**BigInt(rank-4),A=[6n*scale,12n*scale];
    for(let j=0;j<rank-2;j++)A.push(18n*scale*2n**BigInt(j));
    const coefficients=Array(rank+1).fill(0n);
    function terms(i,degree,value){
      if(i===rank){coefficients[degree]+=value;return;}
      terms(i+1,degree,value);
      terms(i+1,degree+1,value*A[i]);
    }
    terms(0,0,1n);
    for(const row of cases) {
      const s=BigInt(row.s),c=BigInt(row.contentFourthRoot);
      if(s!==2n**BigInt(row.a)*3n**BigInt(row.b))throw Error('Bad label');
      const normalized=coefficients.slice(1).map((v,j)=>{
        const k=v*s**BigInt(j+1);
        if(k%(c**4n))throw Error('Content fails');
        coefficientTests++;
        return k/(c**4n);
      });
      if(row.obstruction===null) {
        if(normalized.join(',')!==row.normalizedPolynomial.join(','))throw Error('Polynomial disagreement');
        continue;
      }
      excluded++;
      const p=BigInt(row.obstruction),fourths=new Set();
      for(let n=0n;n<p;n++)fourths.add(String((n**4n)%p));
      for(let x=1n;x<=p;x++) {
        const u=x**4n,factors=A.map(v=>v*s*u+1n),N=factors.reduce((a,b)=>a*b,1n);
        const denom=u*c**4n;
        if((N-1n)%denom)throw Error('Indivisible');
        const value=(N-1n)/denom;
        const incompatible=p!==256n&&factors.some(f=>f%p===0n);
        if(!incompatible&&fourths.has(String(value%p)))throw Error('False obstruction');
        residueChecks++;
      }
    }
  }
  return {excluded,residueChecks,coefficientTests};
}
if(require.main===module){
  const actual=independentReview(require('./verified.json'));
  require('node:assert/strict').deepEqual(actual,require('./independent-receipt.json'));
  console.log(JSON.stringify(actual));
}
