function verify() {
  for (const [left,right] of [[1260*131072,512*1024*315],[1025*315,322875],[7*131072,917504],[32*256,8192]]) {
    if (left!==right) throw Error("incorrect exponent or window coefficient");
  }
  let exact=0;
  for(let t=1;t<=131072;t++){
    const k=31-Math.clz32(t), denom=2n*128n**BigInt(k+1), upper=256n*BigInt(t)**7n;
    if(denom>upper) throw Error("wrong time density coefficient "+t);
    if(denom===upper){if((t&(t-1))!==0)throw Error("incorrect equality");exact++;}
  }
  const max=12000, isPrime=Array(max+1).fill(true);isPrime[0]=isPrime[1]=false;
  for(let d=2;d*d<=max;d++)if(isPrime[d])for(let m=d*d;m<=max;m+=d)isPrime[m]=false;
  let a=1n,b=1n,primes=0;
  for(let x=2;x<=max;x++){
    if(isPrime[x]){a*=BigInt(x-1);b*=BigInt(x);primes++;}
    const t=BigInt(32-Math.clz32(x));
    if(b>256n*t**7n*a)throw Error("exact Euler product failure "+x);
    const D=BigInt(1+101*x+17*x*x), H=1n+8192n*D*t**7n;
    if(32n*D*b>=H*a)throw Error("strict site count failure "+x);
  }
  return {level:1260,grid:[512,1024,1025],geometric_fraction:[322875,131072],coefficients:[256,8192],binary_lengths_checked:131072,equality_at_powers_of_two:exact,physical_full_Euler_products:11999,largest_prime_cutoff:max,primes_seen:primes,strict_integer_windows:11999};
}
console.log(JSON.stringify(verify()));
