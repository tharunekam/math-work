function auditProgression() {
  const bound=200000, sieve = new Uint8Array(bound+1);
  for(let i=2;i*i<=bound;i++) if(!sieve[i]) for(let j=i*i;j<=bound;j+=i)sieve[j]=1;
  function power(a, e, m) {
    let x=a%m,r=1;
    while(e>0){if(e%2)r=(r*x)%m;x=(x*x)%m;e=Math.floor(e/2);}
    return r;
  }
  let pairs=0,directRoots=0,baseModuli=0;
  for(let c=1;c<=512;c++){
    const modulus=4*c,t=modulus-1,a=2*c;
    if((a*a-c)%t!==0 || (2*a)%t!==1%t)throw Error('composite symbol base');
    baseModuli++;
    for(let p=t;p<=bound;p+=modulus) if(!sieve[p]){
      if(p%4!==3 || c%p===0 || power(c,(p-1)/2,p)!==1)throw Error('noninert progression');
      if(p<700){let r=1;while(r<p && (r*r-c)%p!==0)r++;if(r===p)throw Error('root');directRoots++;}
      pairs++;
    }
  }
  let squareWeights=0,productProfiles=0,maxSimultaneous=0,violationsOfOldProductThreshold=0;
  for(let n=2;n<=20000;n+=13){
    const big=BigInt(n);
    const eligible=[];
    for(let p=2;p*p<n;p++)if(!sieve[p] && p%3===2){
      let w=BigInt(p*p);
      while(w*BigInt(p*p)<big)w*=BigInt(p*p);
      if(!(w<big && big<=w*w && big<=BigInt(p*p)*w))throw Error('square weight');
      squareWeights++;eligible.push([BigInt(p),w]);
    }
    const wp=eligible.reduce((v,[p,w])=>v*w,1n);
    if(big**BigInt(eligible.length)>wp*wp)throw Error('product');
    if(eligible.reduce((v,[p,w])=>v*p*p,1n)>=big)violationsOfOldProductThreshold++;
    productProfiles++;maxSimultaneous=Math.max(maxSimultaneous,eligible.length);
  }
  return {upper_prime_bound:bound,coefficients:baseModuli,eligible_prime_coefficient_pairs:pairs,explicit_small_square_roots:directRoots,squared_weight_checks:squareWeights,simultaneous_prime_profiles:productProfiles,maximum_simultaneous_eligible_primes:maxSimultaneous,profiles_exceeding_old_product_cutoff:violationsOfOldProductThreshold};
}
console.log(JSON.stringify(auditProgression(),null,2));
