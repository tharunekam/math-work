function replay() {
  const isPrime=p=>p>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).every(k=>p%k!==0);
  const totals={primes:0,coefficients_with_unit_root:0,comparisons:0,division_true:0,
    descent_factors_observed:0,signed_coordinates:true,largest_p:0,largest_e:4};
  for(let p=3;p<=263;p+=4) {
    if(!isPrime(p))continue;
    ++totals.primes;totals.largest_p=p;
    const P=BigInt(p);
    for(let d=0;d<=60;++d){
      let root=0;
      for(let t=1;t<p;++t)if((t*t-d)%p===0){root=t;break;}
      if(!root)continue;
      ++totals.coefficients_with_unit_root;
      const D=BigInt(d);
      const seeds=[0n,1n,-1n,2n,-3n,BigInt(root),-BigInt(root)];
      for(let i=-8;i<=8;++i)seeds.push(BigInt(i));
      for(let t=1;t<=4;++t){const q=P**BigInt(t);seeds.push(q,-q,2n*q,-3n*q,q+1n,q-1n);}
      const coords=[...new Set(seeds)];
      for(let e=0;e<=4;++e){
        const Q=P**BigInt(e),Q2=Q*Q;
        for(const u of coords)for(const v of coords){
          const value=u*u+D*v*v;
          const l=value%Q2===0n,r=u%Q===0n && v%Q===0n;
          if(l!==r)throw Error('valuation iff failed at '+[p,d,root,e,u,v]);
          ++totals.comparisons;
          if(l)++totals.division_true;
          if(e>0&&l&&u!==0n&&v!==0n)++totals.descent_factors_observed;
        }
      }
    }
  }
  if((3n*3n+4n*4n)%25n!==0n || 3n%5n===0n)throw Error('split-prime check');
  if((9n*1n*1n)%9n!==0n || 1n%3n===0n)throw Error('nonunit check');
  return {...totals,split_prime_counterexample:{p:5,d:1,e:1,u:3,v:4},
    zero_root_counterexample:{p:3,d:9,e:1,u:0,v:1}};
}
console.log(JSON.stringify(replay(),null,2));
