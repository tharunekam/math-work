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

const rows=JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8'));
const pi=makeLehmerPi();
for (const row of rows) {
  const X=row.X, fib=[0,1], counts=[0,0];
  while (fib.at(-1)<=X) fib.push(fib.at(-1)+fib.at(-2));
  for(let s=2;s<fib.length-1;s++) for(let t=2;fib[t]**2<=X;t++) {
    if(s%3===0 && t%3===0)continue;
    const cost=fib[s]+fib[t]**2;
    if(cost+3<=X) counts[(1+cost)%2]+=pi(X-cost)-1;
  }
  if(counts[0]!==row.evenInputs || counts[1]!==row.oddInputs)throw Error("count mismatch at "+X);
  console.log(X,counts[0],counts[1]);
}
