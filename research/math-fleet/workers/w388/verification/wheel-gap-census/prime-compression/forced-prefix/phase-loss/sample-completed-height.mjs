function sample(){
  let seed=0xb3886871>>>0;
  function draw(){seed ^= seed<<13;seed ^= seed>>>17;seed ^= seed<<5;return seed>>>0;}
  function mod(p){
    const bound=4294967295-(4294967295%p);
    let n;do{n=draw()-1;}while(n>=bound);
    return n%p;
  }
  function primes(n){
    const seen=new Uint8Array(n+1),p=[];
    for(let i=2;i<=n;++i)if(!seen[i]){
      p.push(i);
      for(let j=i*i;j<=n;j+=i)seen[j]=1;
    }
    return p;
  }
  const out=[];
  for(const x of [1000,10000,100000])for(const alpha of [0.4711,0.6,0.8]){
    const u=Math.floor(alpha*x),all=primes(x),old=all.filter(p=>p<=u),fresh=all.filter(p=>p>u);
    const r=fresh.length,theta=old.reduce((v,p)=>v*(1-1/p),1),center=r/theta,cap=2*fresh[0];
    const normalized=[];
    let count=0,sum=0,sum2=0;
    const nTrials=192;
    for(let rep=0;rep<nTrials;++rep){
      const hit=new Uint8Array(cap+1);
      for(const p of old){
        const a=mod(p);
        for(let n=(a||p);n<=cap;n+=p)hit[n]=1;
      }
      let num=0,T=null;
      for(let n=1;n<=cap;++n)if(hit[n]===0&&++num===r+1){T=n;break;}
      if(T===null)continue;
      const z=(theta*(T-1)-r)/Math.sqrt(r);
      normalized.push(z);
      ++count;sum+=z;sum2+=z*z;
    }
    normalized.sort((a,b)=>a-b);
    out.push({x,u,alpha,r,theta,arithmeticCenter:center,firstFreshPrime:fresh[0],
      trials:nTrials,certifiedBySpan:count,normalizedMean:sum/count,
      normalizedVariance:sum2/count-(sum/count)**2,
      quantiles:[0.1,0.5,0.9].map(q=>normalized[Math.floor(q*(count-1))])});
  }
  return out;
}

console.log(JSON.stringify(sample(),null,2));
