function verifyUniform() {
  const limit=10001, primes=new Uint8Array(limit+1).fill(1);
  primes[0]=primes[1]=0;
  for(let d=2;d*d<=limit;d++)if(primes[d])for(let n=d*d;n<=limit;n+=d)primes[n]=0;
  let u=1n,v=1n,odd=0,squares=0;
  for(let x=1;x<=limit;x++){
    const n=BigInt(x);
    if(primes[x]){u*=n-1n;v*=n;}
    if(x>=3&&x%2===1){if(v*v>4n*n*u*u)throw Error("odd density failed");odd++;}
    const root=Math.floor(Math.sqrt(x));
    if(root>=3&&root%2===1&&root*root===x){
      if(v>2n*BigInt(root)*u)throw Error("odd-square density failed");squares++;
    }
  }
  let cutoffs=0;
  for(let count=0;count<=256;count++){
    const k=BigInt(count),s=16n*k+15n,x=s*s,D=2n**23n*s**58n,H=16n*s*(D+k+1n);
    if(x<2n||s<16n*k||16n*(k+1n)<s)throw Error("cutoff capacity failed");
    // Fractions here all have denominators dividing 16*s*x.
    const clear=16n*s*x;
    const small=(H*clear)/(8n*s)-D*clear,large=k*((H*clear)/x+clear);
    if(small-large<clear||H>2n**264n*(k+1n)**59n)throw Error("uniform interval implication failed");
    cutoffs++;
  }
  let assignments=0,checks=0;
  for(const cutoff of [2,3,5]){
    const all=[2,3,5,7].slice(0,cutoff===2?2:cutoff===3?3:4),res=Array(all.length).fill(0);
    function run(i){
      if(i<all.length){for(let a=0;a<all[i];a++){res[i]=a;run(i+1);}return;}
      assignments++;
      for(const origin of [-13,-2,-1,0,3,17])for(const H of [0,1,2,7,17,31]){
        const mod=(a,p)=>(a%p+p)%p;
        let small=0,full=0;
        for(let n=1;n<=H;n++){
          const x=origin+n;if(all.every((p,j)=>p>cutoff||mod(x,p)!==res[j]))small++;
          if(all.every((p,j)=>mod(x,p)!==res[j]))full++;
        }
        const large=all.filter(p=>p>cutoff).reduce((total,p)=>total+Math.floor(H/p)+1,0);
        if(small-full>large)throw Error("large residue covering capacity failed");
        checks++;
      }
    }
    run(0);
  }
  return {odd_cutoffs:odd,odd_square_cutoffs:squares,largest_density_cutoff:limit,
    exact_budget_checks:cutoffs,prime_factor_budgets:[0,256],residue_assignments:assignments,
    signed_interval_checks:checks,tail_bound:"sum of floor(H/p)+1 per large prime",
    formal_target:"IsJacobsthalBound k (2^264*(k+1)^59)",lean_status:"pending"};
}

process.stdout.write(JSON.stringify(verifyUniform(),null,2)+"\n");
