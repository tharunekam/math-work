import assert from "node:assert/strict";

const M=83886, a=47386, primes=[2,3,11,31,41], T=120;
assert.equal(primes.reduce((p,q)=>p*q,1),M);
const fib=[0,1];
while(fib.length<=T+1)fib.push((fib.at(-1)+fib.at(-2))%M);
assert.deepEqual(fib.slice(T,T+2),[0,1]);
const residues=[],possible={};
for(let i=0;i<T;i++){
 const h=fib[i]**2%M, r=(a+M-h)%M;
 const divisor=primes.find(q=>r%q===0);
 assert.ok(divisor);
 residues.push([i,r,divisor]);
 for(const p of primes)if((p+h)%M===a)(possible[p]??=[]).push(i);
}
assert.deepEqual(possible,{31:[20,40,80,100]});
const F=[0n,1n];while(F.length<=40)F.push(F.at(-1)+F.at(-2));
const first=31n+F[20]**2n;
assert.equal(first,45765256n);assert.equal(first%BigInt(M),BigInt(a));
console.log(JSON.stringify({M,a,T,modulusPrimes:primes,possible,first:String(first),residues}));
