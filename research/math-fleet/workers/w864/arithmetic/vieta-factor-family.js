'use strict';

function power(base, exponent, modulus) {
  let r=1n;
  while(exponent) {
    if(exponent & 1n) r=r*base%modulus;
    base=base*base%modulus;
    exponent >>= 1n;
  }
  return r;
}
function search(gFirst,gLast,maxBits) {
  const cap=1n<<BigInt(maxBits);
  const summary={gFirst,gLast,maxBits,candidates:0,lowerPass:0,upperPass:0,hits:[],firstLower:[],firstUpper:[]};
  for(let i=gFirst;i<=gLast;++i) {
    const g=BigInt(i),h=g*g;
    let previous=0n,k=g;
    for(let n=1;k<cap;++n) {
      const next=h*k-previous;
      if(n>=3 && k>200000000000n) {
        const p=1n+k*previous,q=1n+k*next,e=k**4n;
        if(p*q!==e+1n) throw Error('factorization failed');
        ++summary.candidates;
        const left=power(3n,e,p)===1n, right=power(3n,e,q)===1n;
        if(left) {
          ++summary.lowerPass;
          if(summary.firstLower.length<5) summary.firstLower.push([i,n,k.toString()]);
        }
        if(right) {
          ++summary.upperPass;
          if(summary.firstUpper.length<12) summary.firstUpper.push([i,n,k.toString()]);
        }
        if(left && right && power(3n,e,e+1n)===1n) summary.hits.push([i,n,k.toString()]);
      }
      [previous,k]=[k,next];
    }
  }
  return summary;
}

if(require.main===module) console.log(JSON.stringify(search(2,5000,320),null,2));
