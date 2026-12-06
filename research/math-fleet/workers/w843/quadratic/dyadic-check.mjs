function checkDyadicBounds() {
  const maxJ=5, maximum=2**(5*maxJ), composite=new Uint8Array(maximum/2);
  for(let p=3;p*p<=maximum;p+=2)if(!composite[(p-1)/2])
    for(let m=p*p;m<=maximum;m+=2*p)composite[(m-1)/2]=1;
  const counts=Array(5*maxJ).fill(0);counts[0]=1;
  for(let n=3;n<=maximum;n+=2)if(!composite[(n-1)/2])counts[Math.floor(Math.log2(n))]++;
  const rows=[];
  for(let j=1;j<=maxJ;j++){
    const top=5*j, denominator=2n**BigInt(top-1), blocks=[];
    let numerator=0n, tailCount=0;
    for(let m=4*j;m<top;m++){
      const k=counts[m], q=2**m;
      if(m*k>2*q)throw Error("central binomial bound failed");
      numerator+=BigInt(k)*(denominator/BigInt(q));tailCount+=k;
      blocks.push({exponent:m,primes:k,exponent_times_count:m*k,binomial_upper_exponent:2*q});
    }
    if(2n*numerator>denominator)throw Error("reciprocal tail upper bound exceeds a half");
    const first=j===1?2:2**(5*(j-1))+1, z=2**(4*j);
    if(BigInt(z)**5n>=2n**20n *BigInt(first)**4n||2*(2**top+1)+1>64*first+1)
      throw Error("all-cutoff conversion failed at the smallest cutoff of its block");
    rows.push({j,cutoffs:[first,2**top],wheel_cutoff:z,tail_primes:tailCount,
      reciprocal_upper_numerator:numerator.toString(),reciprocal_upper_denominator:denominator.toString(),blocks});
  }
  return {last_cutoff:maximum,total_primes:counts.reduce((a,b)=>a+b,0),rows};
}
console.log(JSON.stringify(checkDyadicBounds(), null, 2));
