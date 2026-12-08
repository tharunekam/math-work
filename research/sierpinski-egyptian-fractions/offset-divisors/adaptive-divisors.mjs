/** Factor the three cofactors and independently test their full divisor sets. */
function factors(n,primes) {
 const result=[];
 for(const q of primes) {
   if(q*q>n) break;
   while(n%q===0){result.push(q);n/=q;}
 }
 if(n>1)result.push(n);
 return result;
}
function divisorResidues(fs,m) {
 let residues=new Set([1]);
 for(const q of fs) {const before=Array.from(residues); for(const r of before)residues.add((r*q)%m);}
 return residues;
}
export function verify(limit=10000) {
 const upper=60*limit+1, sieve=new Uint8Array(upper+1),primes=[];
 for(let q=2;q<=upper;q++)if(!sieve[q]){primes.push(q);if(q*q<=upper)for(let t=q*q;t<=upper;t+=q)sieve[t]=1}
 let complete=0, squareDivisorClasses=0, direct=0;
 const last=[], quadraticPrimeClasses=new Set();
 for(let k=0;k<=limit;k++) {
   const p=60*k+1, ns=[(p+1)/2,(p+5)/6,(p*p+5)/6];
   const split=ns.map(n=>factors(n,primes)), original=[p+1,p+5,p*p+5].map(n=>factors(n,primes));
   if(original.some((fs,i)=>fs.reduce((a,b)=>a*b,1)!==[p+1,p+5,p*p+5][i]))throw Error('factor');
   const actual=original.every(fs=>!divisorResidues(fs,5).has(4));
   const normalized=split.every(fs=>fs.every(q=>q%5===1));
   if(actual!==normalized)throw Error('adaptive characterization');
   if(actual) {
    ++complete; last.push(p); if(last.length>12)last.shift();
    const r=divisorResidues(split[2],20); if(r.size!==1||!r.has(1))throw Error('quadratic lift');
    for(const q of split[2]) quadraticPrimeClasses.add(q);
    squareDivisorClasses+=r.size;
   }
   if(original.every(fs=>!fs.some(q=>q%5===4))&&!actual)++direct;
 }
 return {indices:limit+1,pMax:upper,adaptiveTrue:complete,
   trueWithQuadraticDivisorsMod20:squareDivisorClasses,distinctQuadraticPrimes:quadraticPrimeClasses.size,
   examples:last,primeOnlyFalsePositives:direct};
}
console.log(JSON.stringify(verify(),null,2));
