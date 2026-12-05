"use strict";
// Exact arithmetic for the 3-free case of 2*phi(n)=n+1, omega(n+1)<=2.
const gcd = (a,b) => b === 0n ? a : gcd(b, a % b);
function fraction(a,b) {
  if (b <= 0n) throw Error("positive denominator required");
  const g = gcd(a,b);
  return [a/g,b/g];
}
function times(x,y) {return fraction(x[0]*y[0],x[1]*y[1]);}
function check(ok,line) {if (!ok) throw Error(line);}
function isPrime(p) {
  if (p<2n) return false;
  for (let d=2n;d*d<=p;d++) if (p%d===0n) return false;
  return true;
}
function run() {
  const primes=[];
  for (let a=1n;a<=7n;a++) for (let e=0n;e<=4n;e++) {
    const p=1n+2n**a*3n**e;
    if (p>=5n && isPrime(p)) primes.push(p);
  }
  primes.sort((a,b)=>a<b?-1:a>b?1:0);
  const tail=fraction(3n*(243n+128n),2n*128n*243n);
  const lower=primes.reduce((v,p)=>times(v,[p-1n,p]),fraction(tail[1]-tail[0],tail[1]));
  check(100n*lower[0]>51n*lower[1],"insufficient Euler bound");
  const small=[];
  for (let n=1n;n<=50n;n++) {
    if (n%3n===0n) continue;
    let phi=0n;
    for(let k=1n;k<=n;k++) if(gcd(n,k)===1n) phi++;
    if(2n*phi===n+1n) small.push(n);
  }
  check(small.join(",")==="1","unexpected small solution");
  const fermat=[3n,5n,17n,257n,65537n];
  check(fermat.every(isPrime),"failed Fermat factors");
  let n=1n,phi=1n;
  const all=[];
  for(let k=0;k<=fermat.length;k++) {
    check(n+1n===2n*phi && n+1n===2n**(2n**BigInt(k)),"witness failed");
    all.push(n);
    if(k<fermat.length) {n*=fermat[k];phi*=fermat[k]-1n;}
  }
  return ["finite rectangle: "+primes.join(", "), "outer reciprocal bound: "+tail.join("/"),
    "Euler lower bound: "+lower.join("/"), "positive margin numerator for lower - 51/100: "+
    (100n*lower[0]-51n*lower[1]), "3-free solutions up to 50: "+small.join(", "),
    "six verified full witnesses: "+all.join(", ")].join("\n");
}
console.log(run());
