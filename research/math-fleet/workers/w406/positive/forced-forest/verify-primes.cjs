"use strict";

// A successful large-prime lookup uses only the supplied complete factorizations
// and the two modular order conditions in Mathlib's lucas_primality theorem.
function verifyPrimeArchive(rows) {
  const lookup=new Map(rows.map(a=>[BigInt(a.n),a]));
  if (lookup.size!==rows.length) throw Error("Repeated Lucas certificate");
  const known=new Map(),used=new Set(),limit=2097151;
  const small=[],marked=new Uint8Array(limit+1);
  for (let n=2;n<=limit;n++) if(!marked[n]) {
    small.push(n);for(let j=n*n;j<=limit;j+=n)marked[j]=1;
  }
  function power(a,e,m) {
    let r=1n;
    while(e>0n){if(e%2n===1n)r=r*a%m;e/=2n;a=a*a%m}
    return r;
  }
  function prime(n) {
    if(n<2n)return false;
    if(known.has(n))return known.get(n);
    if(n < 4398046511104n) {
      const v=Number(n);let result=true;
      for(const p of small){if(p*p>v)break;if(v%p===0){result=false;break}}
      known.set(n,result);return result;
    }
    const row=lookup.get(n);
    if(!row)return false;
    const factors=row.factors.map(BigInt),a=BigInt(row.witness);
    if(!factors.every(p=>p>=2n&&p<n)||factors.reduce((x,f)=>x*f,1n)!==n-1n||
      !factors.every(prime)||power(a,n-1n,n)!==1n||
      [...new Set(factors)].some(p=>power(a,(n-1n)/p,n)===1n))throw Error("Invalid Lucas certificate at "+n);
    used.add(n);known.set(n,true);return true;
  }
  return {prime,used};
}
module.exports={verifyPrimeArchive};