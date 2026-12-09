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

function verifyDistinctFamilies(pi) {
  const caps=[10000,100000,1000000,40000000,100000000,250000000];
  const rows=[];
  for(const X of caps){
    const fib=[0,1];
    while(fib.at(-1)<X)fib.push(fib.at(-1)+fib.at(-2));
    const shifts=new Set(), separated=new Set();
    let indexed=0,distinct=0,retained=0,pairs=0;
    for(let s=2;fib[s]<=X-4;s++){
      for(let t=2;fib[t]**2<=X-3-fib[s];t++){
        const f=fib[s],g=fib[t]**2,d=f+g;
        if(f%2===0 && g%2===0)continue;
        const count=pi(X-d)-1;
        pairs++;
        indexed+=count;
        if(!shifts.has(d))distinct+=count;
        shifts.add(d);
        if(s>=3 && t>=3 && 8*Math.min(f,g)<Math.max(f,g)){
          if(separated.has(d))throw Error("repeated separated shift at "+d);
          separated.add(d);
          retained+=count;
        }
      }
    }
    if(!(retained<=distinct && distinct<=indexed))throw Error("incidence inclusion failed");
    if(X===40000000 && indexed!==1289493279)throw Error("40M total mismatch");
    if(X===250000000 && indexed!==8955755389)throw Error("250M total mismatch");
    rows.push({X,indexedTriples:indexed,distinctPrimeIncidences:distinct,separatedPrimeIncidences:retained,duplicatePrimeIncidences:indexed-distinct,legalPairs:pairs,distinctShifts:shifts.size,separatedShifts:separated.size});
  }
  return rows;
}

console.log(JSON.stringify(verifyDistinctFamilies(makeLehmerPi()),null,2));
