function saturatedCensus(Q,primes,rank,allowance) {
  const depth=rank+allowance.reduce((a,b)=>a+b,0),ring=new Float64Array(depth+1);
  const first=[],minimum=allowance.map(()=>Infinity);
  let n=0,maximum=0,winners=[],oldCount=0;
  function append(u) {
    if(n<depth)first.push(u);
    ring[n%(depth+1)]=u;
    for(let i=0;i<allowance.length;i++) {
      const h=allowance[i]; if(n<h)continue;
      const left=ring[(n-h)%(depth+1)]; if(left<Q)minimum[i]=Math.min(minimum[i],u-left);
    }
    if(n>=depth) {
      const j=n-depth,left=ring[j%(depth+1)],span=u-left;
      if(left<Q&&span>=maximum){
        if(span>maximum){maximum=span;winners=[];oldCount=0;}
        winners.push(Array.from({length:depth+1},(_,i)=>ring[(j+i)%(depth+1)]));
        oldCount++;
      }
    }
    n++;
  }
  function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
  for(let u=0;u<Q;u++)if(gcd(u,Q)===1)append(u);
  const phi=n;
  for(let i=0;i<depth;i++)append(first[i%phi]+(Math.floor(i/phi)+1)*Q);
  if(primes.some((q,i)=>q*minimum[i]<maximum))throw Error('upper-cap hypothesis failed');
  const phases=primes.reduce((a,b)=>a*b,1); let count=0,earliest=Infinity;
  for(const w of winners)for(let t=0;t<phases;t++){
    const a=w[0]+t*Q,b=w[depth]+t*Q;
    if(primes.some(q=>a%q===0||b%q===0))continue;
    let survivors=0;
    for(let i=1;i<depth;i++)if(primes.every(q=>(w[i]+t*Q)%q!==0))survivors++;
    if(survivors===rank-1){count++;earliest=Math.min(earliest,a);}
  }
  return {Q,phi,primes,rank,allowance,old_rank:depth,minimum,upper:maximum,
          old_maximizers:oldCount,attaining_starts:count,least_start:count?earliest:null};
}

const result=[saturatedCensus(9699690,[23,29,31],10,[2,2,2]),saturatedCensus(9699690,[23,29,31],9,[2,2,2])];
process.stdout.write(JSON.stringify(result,null,2)+"\n");
