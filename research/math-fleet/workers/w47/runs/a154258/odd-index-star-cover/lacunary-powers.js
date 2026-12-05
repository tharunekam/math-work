"use strict";
function check() {
  const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
  const small=[[7,[29,211]],[11,[199,9901]],[13,[79,521,859]],[17,[919,3469,3571]]];
  const cases=[];
  for(const [q,primes] of small){
    let a=0n,b=1n;
    for(let i=0;i<6*q;i++)[a,b]=[b,a+b];
    const G=gcd(a,b-1n);
    let product=4n;
    for(const p of primes){
      for(let d=2;d*d<=p;d++)if(p%d===0)throw Error("factor is composite");
      product*=BigInt(p);
    }
    if(G!==product)throw Error("incomplete factorization");
    cases.push({q,G:String(G),odd_primes:primes});
  }
  const bounds=[[4,7],[6,19],[9,97],[9,121]];
  for(const [a,b] of bounds)if(!(13n**BigInt(a)<BigInt(b)*8n**BigInt(a)))throw Error("log bound");
  if(2*24+56+63!==167||167>=168)throw Error("seven budget");
  return {cases,power_bounds:bounds,seven_budget:[167,168],all_passed:true};
}
if(typeof module!=="undefined") console.log(JSON.stringify(check()));
