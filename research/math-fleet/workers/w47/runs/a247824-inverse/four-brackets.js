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

function fourSlopeBrackets(pi,lowerCrossings,cap){
  const n=1322164, pn=20868473;
  return lowerCrossings.map(record=>{
    const slope=record.slope, floor=record.firstIndexAtOrAboveLine, upperChain=[cap];
    function threshold(m){return slope*(m+n)-pn;}
    while(upperChain.length<=1000){
      const upper=upperChain.at(-1), next=Math.min(upper,pi(threshold(upper)));
      if(next===upper)break;
      upperChain.push(next);
    }
    const top=upperChain.at(-1);
    if(top<floor-1||upperChain.length>1000)throw Error('bounds failed '+slope+' '+top+' '+floor+' '+upperChain.length);
    const zero=[],below=[],above=[];
    for(let m=floor;m<=top;m++){
      const t=threshold(m), before=pi(t-1),through=pi(t);
      if(before<m&&m<=through)zero.push(m);
      else if(m<=before)below.push(m);else above.push(m);
    }
    let intervals=[];
    for(const [sign,rows] of [["below",below],["above",above],["equal",zero]]){
      for(let i=0;i<rows.length;){const start=rows[i];let j=i+1;
        while(j<rows.length&&rows[j]===rows[j-1]+1)j++;
        intervals.push({sign,first:start,last:rows[j-1]});i=j;}
    }
    intervals.sort((a,b)=>a.first-b.first);
    return {slope,initialUpper:cap,certifiedFirstCrossing:floor,descendingUpdates:upperChain.length-1,finalUpper:top,possibleIndices:top-floor+1,equalities:zero,belowInBracket:below.length,aboveInBracket:above.length,signIntervals:intervals,upperChain};
  });
}
const fs=require("node:fs");
const primeCounts=makeLehmerPi();
const crossings=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
console.log(JSON.stringify(fourSlopeBrackets(primeCounts,crossings,40000000),null,2));
