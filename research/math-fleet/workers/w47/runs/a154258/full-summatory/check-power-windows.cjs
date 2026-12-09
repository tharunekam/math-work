function makeLehmerPi() {
  const smallLimit=1000000, composite=new Uint8Array(smallLimit+1);
  const primes=[],counts=new Uint32Array(smallLimit+1);
  for(let i=2;i<=smallLimit;i++){
    if(!composite[i]){
      primes.push(i);
      if(i*i<=smallLimit)for(let j=i*i;j<=smallLimit;j+=i)composite[j]=1;
    }
    counts[i]=primes.length;
  }
  const wheels=[{period:1,count:new Uint32Array([0,1])}];
  for(let s=1;s<=6;s++){
    const p=wheels[s-1].period*primes[s-1], count=new Uint32Array(p+1);
    for(let i=1;i<=p;i++)count[i]=count[i-1]+Number(primes.slice(0,s).every(a=>i%a!==0));
    wheels.push({period:p,count});
  }
  const partialMemo=new Map(), piMemo=new Map();
  function phi(x,s){
    if(x===0)return 0;
    if(s<=6){
      const {period,count}=wheels[s];
      return Math.floor(x/period)*count[period]+count[x%period];
    }
    if(x<=smallLimit && primes[s-1]*primes[s-1]>x)
      return Math.max(1,counts[x]-s+1);
    const key=x*64+s;
    if(partialMemo.has(key))return partialMemo.get(key);
    const value=phi(x,s-1)-phi(Math.floor(x/primes[s-1]),s-1);
    partialMemo.set(key,value);
    return value;
  }
  function iroot(n,power){
    let x=Math.floor(n**(1/power));
    while((x+1)**power<=n)x++;
    while(x**power>n)x--;
    return x;
  }
  function pi(x){
    if(x<2)return 0;
    if(x<=smallLimit)return counts[x];
    if(piMemo.has(x))return piMemo.get(x);
    const a=counts[iroot(x,4)], b=counts[iroot(x,2)], c=counts[iroot(x,3)];
    let value=phi(x,a)+(b+a-2)*(b-a+1)/2;
    for(let i=a;i<b;i++){
      const w=Math.floor(x/primes[i]);
      value-=pi(w);
      if(i<c){
        const lim=counts[iroot(w,2)];
        for(let j=i;j<lim;j++) value-=pi(Math.floor(w/primes[j]))-j;
      }
    }
    if(!Number.isSafeInteger(value))throw Error("inexact combinatorial prime count");
    piMemo.set(x,value);
    return value;
  }
  return pi;
}

function powerWindowCounts(pi) {
  const cutoffs=[10000,100000,1000000,40000000,100000000,250000000];
  return cutoffs.map(X=>{
    const fib=[0,1];
    while(fib.at(-1)<X)fib.push(fib.at(-1)+fib.at(-2));
    const multiplicity=new Map();
    for(let s=2;fib[s]<=X-4;s++){
      for(let t=2;fib[t]**2<=X-3-fib[s];t++){
        if(fib[s]%2===0 && fib[t]%2===0)continue;
        const w=fib[s]+fib[t]**2;
        multiplicity.set(w,1+(multiplicity.get(w)??0));
      }
    }
    const indexed=[0,0,0,0],distinct=[0,0,0,0];
    const half=Math.floor(X/2)+1;
    for(const [w,m] of multiplicity){
      const fourth=BigInt(w)**4n;
      for(let k=1;k<=4;k++){
        const power=n=>BigInt(n)**BigInt(k);
        if(power(X)<fourth)continue;
        let low=half,high=X;
        while(low<high){
          const mid=Math.floor((low+high)/2);
          if(power(mid)>=fourth)high=mid;
          else low=mid+1;
        }
        const lower=Math.max(2,low-w-1);
        const count=Math.max(0,pi(X-w)-pi(lower));
        distinct[k-1]+=count;
        indexed[k-1]+=count*m;
      }
    }
    if(X===10000){
      const prime=new Uint8Array(X+1).fill(1);
      prime[0]=prime[1]=prime[2]=0;
      for(let i=2;i*i<=X;i++)for(let j=i*i;j<=X;j+=i)prime[j]=0;
      const direct=[0,0,0,0];
      for(let n=half;n<=X;n++){
        for(const w of multiplicity.keys()){
          if(w>n || !prime[n-w])continue;
          let nPow=1n;
          for(let k=1;k<=4;k++){
            nPow*=BigInt(n);
            if(BigInt(w)**4n<=nPow)direct[k-1]++;
          }
        }
      }
      if(direct.some((x,i)=>distinct[i]!==x))throw Error("direct sieve disagreement");
    }
    return {X,blockStart:half,exponents:["1/4","1/2","3/4","1"],indexed,distinct};
  });
}

console.log(JSON.stringify(powerWindowCounts(makeLehmerPi()),null,2));
