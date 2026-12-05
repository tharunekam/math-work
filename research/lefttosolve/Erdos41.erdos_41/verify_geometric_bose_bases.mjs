// Exhaust the period in the exponent a, using exact integer arithmetic.
const primes=[2,3,5,7,11,13,17,19,23,29,31];
function gcd(x,y) {
  while(y!==0n) [x,y]=[y,x%y];
  return x;
}
const rows=primes.map(prime=>{
  const p=BigInt(prime), accepted=[];
  for(let j=1;j<=18;++j) {
    const u=p**BigInt(j), reduced=u-1n;
    let q=1n, found=false;
    for(let a=1;a<=j;++a) {
      q=(q*p)%reduced;
      if(gcd(reduced,q*q+q+1n)>1n) {found=true;break;}
    }
    if(found!==(j%3===0 || u%3n===1n)) throw Error('criterion mismatch '+prime+'^'+j);
    if(found) accepted.push(j);
  }
  return {prime,accepted};
});
console.log(JSON.stringify({command:'node verify_geometric_bose_bases.mjs',cases:primes.length*18,rows},null,2));
