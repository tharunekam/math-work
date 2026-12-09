const fs=require("node:fs");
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

function verifyReverseFloors(data){
  const pi=makeLehmerPi();
  const calibrations=[[100000,9592],[1000000,78498],[10000000,664579],[100000000,5761455],[20868472,1322163],[20868473,1322164]];
  for(const [x,expected] of calibrations)if(pi(x)!==expected)throw Error("independent calibration failed at "+x);
  return data.map(row=>{
    const {slope,bound,exactMinimumStartByBudget:floors}=row;
    const forward=a=>Math.max(a,Math.min(1748116320732,1+pi(slope*(a+1322164)-20868473-1)));
    if(forward(bound)!==bound || floors[0]!==bound || floors.at(-1)!==0)throw Error("incorrect terminal");
    const rows=[];
    for(let t=1;t<floors.length;t++){
      const threshold=floors[t-1], start=floors[t];
      const predecessorValue=start>0?forward(start-1):null;
      const firstValue=forward(start);
      if((predecessorValue!==null&&predecessorValue>=threshold)||firstValue<threshold)throw Error("incorrect inverse boundary at "+t);
      rows.push({budget:t,targetAtPriorBudget:threshold,minimumStart:start,valueJustBelow:predecessorValue,valueAtMinimum:firstValue});
    }
    const byTime=floors.map((x,i)=>i===0?1:floors[i-1]-x);
    if(byTime.reduce((a,b)=>a+b,0)!==bound+1)throw Error("incomplete basin");
    return {slope,bound,upperExclusiveAtEveryBudget:bound+1,budgets:rows.length,checkedOneStepThresholds:rows.length,checksOfBothNeighbors:rows.filter(r=>r.valueJustBelow!==null).length,terminalIsFixed:true,countStarts:bound+1,exactFirstArrival:byTime,certificates:rows};
  });
}
const plan=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
console.log(JSON.stringify(verifyReverseFloors(plan),null,2));
