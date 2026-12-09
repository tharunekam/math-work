function verifyChains(adaptive = false) {
  function modPow(a,e,p) {
    let y=1;while(e){if(e%2===1)y=y*a%p;a=a*a%p;e=Math.floor(e/2);}return y;
  }
  function distinctPrimes(n) {
    const result=[];
    for(let d=2;d*d<=n;++d)if(n%d===0){result.push(d);while(n%d===0)n/=d;}
    if(n>1)result.push(n);
    return result;
  }
  function nextPrime(x) {
    for(let p=x+1;p<=2*x;++p)if(distinctPrimes(p).join()==String(p))return p;
    throw Error('empty Bertrand interval');
  }
  function add(P,D,K) {
    const prime=nextPrime(K*(D+1)),M=prime*(prime-1),L=M+D+1,fac=distinctPrimes(prime-1);
    let g=2;while(fac.some(d=>modPow(g,(prime-1)/d,prime)===1))++g;
    const T=[];let value=1;
    for(let i=0;i<prime-1;++i){const x=i+(prime-1)*(((i-value)%prime+prime)%prime);T.push(L+x);value=value*g%prime;}
    T.sort((a,b)=>a-b);
    const bad=new Set(),forbiddenSeen=new Set();
    for(let j=0;j<T.length;++j)for(let i=j-1;i>=0&&T[j]-T[i]<=D;--i){
      const delta=T[j]-T[i];
      if(forbiddenSeen.has(delta))throw Error('repeated upper difference');
      forbiddenSeen.add(delta);bad.add(T[j]);
    }
    const S=P.concat(T.filter(x=>!bad.has(x))),cap=2*prime*prime;
    if(bad.size>D||K*S.length<(K-1)*prime||S.some(x=>x<=0||x>cap))throw Error('extension bounds');
    const sums=new Uint8Array(Math.floor(2*cap/8)+1);
    let pairs=0;
    for(let i=0;i<S.length;++i)for(let j=0;j<=i;++j){
      const sum=S[i]+S[j],byte=sum>>3,bit=1<<(sum&7);
      if(sums[byte]&bit)throw Error('repeated sum');
      sums[byte]|=bit;++pairs;
    }
    return {S,cap,prime,pairs};
  }
  let cases=0,pairs=0,cutoffs=0,plateaus=0;
  const data=[];
  const profiles = adaptive ? [
    n => 2 + Math.floor(Math.log2(n + 1) / 2),
    n => 2 + Math.floor(Math.sqrt(Math.log2(n + 1))),
    n => 2 + Math.floor(Math.log2(1 + Math.log2(n + 1))),
    n => 3 + Math.floor(Math.log2(n + 1) / 4),
  ] : [2,3,4,5].map(k => () => k);
  for(const gain of profiles)for(const P of [[],[1],[2],[1,2]]){
    const firstGain = gain(2);
    const first = add(P,2,firstGain);
    const secondGain = gain(first.cap);
    const second = add(first.S,first.cap,secondGain);
    if(second.S.filter(x=>x<=2).join()!==P.join())throw Error('seed');
    for(const [stage,K] of [[first,firstGain],[second,secondGain]])
      if(BigInt(K-1)**2n*BigInt(stage.cap)>2n*BigInt(K)**2n*BigInt(stage.S.length)**2n)throw Error('peak');
    const pts=second.S;
    for(let j=0;j<pts.length;++j){
      const lo=Math.max(first.cap,pts[j]),hi=j+1<pts.length?pts[j+1]-1:second.cap;
      if(hi<lo)continue;
      if(BigInt(hi)>2048n*BigInt(gain(lo))**2n*BigInt(j+1)**4n)throw Error('lower bound');
      cutoffs+=hi-lo+1;++plateaus;
    }
    ++cases;pairs+=first.pairs+second.pairs;
    if(P.length===2)data.push({...(adaptive ? {firstGain,secondGain} : {K:firstGain}),first_prime:first.prime,first_count:first.S.length,second_prime:second.prime,second_count:second.S.length,second_cap:second.cap});
  }
  return {two_stage_chains:cases,exhaustive_pair_sums:pairs,all_cutoffs_via_plateaus:cutoffs,plateaus,seed_1_2_results:data,result:'pass'};
}
console.log(JSON.stringify(verifyChains(process.argv.includes('--adaptive')),null,2));
