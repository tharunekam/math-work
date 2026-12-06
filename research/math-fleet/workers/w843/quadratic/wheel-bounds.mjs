function wheelBounds(cutoffs) {
  const xmax = Math.max(...cutoffs), composite = new Uint8Array(xmax+1), primes = [];
  for(let n=2;n<=xmax;n++)if(!composite[n]){primes.push(n);for(let m=n*n;m<=xmax;m+=n)composite[m]=1;}
  function bound(x) {
    const all=primes.filter(p=>p<=x);let wheel=1n, result=null;
    for(let prefix=0;prefix<=all.length;prefix++){
      const z=prefix?all[prefix-1]:1;
      if(prefix)wheel*=BigInt(z);
      if(result && wheel>=BigInt(result.upper_exclusive))break;
      const tail=all.slice(prefix), sum=tail.reduce((a,p)=>a+1/p,0);
      if(sum>=1)continue;
      const limit=Math.ceil((tail.length+2)/(1-sum))+5;
      if(limit>3_000_000)continue;
      const jumps=new Uint32Array(limit+1);
      for(const p of tail)for(let t=p;t<=limit;t+=p)jumps[t]++;
      let capacity=tail.length;
      for(let h=1;h<=limit;h++){
        if(capacity<h){
          const direct=tail.reduce((a,p)=>a+Math.floor((h-1)/p)+1,0);
          if(direct!==capacity)throw Error('inconsistent capacity');
          const upper=BigInt(h)*wheel;
          if(result===null||upper<BigInt(result.upper_exclusive))result={cutoff:x,wheel_cutoff:z,period:wheel.toString(),index_length:h,tail_primes:tail.length,sum_of_capacities:capacity,upper_exclusive:upper.toString()};
          break;
        }
        capacity+=jumps[h];
      }
    }
    if(!result)throw Error('no budget found');
    return result;
  }
  return cutoffs.map(bound);
}

console.log(JSON.stringify(wheelBounds([5,7,11,19,31,61,83,101,137,251,541,997,2003,5003,10007]), null, 2));
