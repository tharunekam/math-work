"use strict";
const runs=[];
for(const primes of [[2,3,5],[2,3,5,7],[2,3,5,7,11]]){
  const P=primes.reduce((a,b)=>a*b,1);
  for(const H of [12,25,50,90,150]){
    const all=new Map();
    for(let t=0;t<P;t++){
      const hits=[];for(let i=1;i<=H;i++)if(primes.every(p=>(i+t)%p!==0))hits.push(i);
      const key=hits.join(",");const row=all.get(key)||{count:0,hits};row.count++;all.set(key,row);
    }
    let rows=0,exact=0;
    for(const {hits,count} of all.values()){
      const absent=primes.map(p=>p-new Set(hits.map(x=>x%p)).size);
      if(absent.some(n=>n<=0))throw Error("missing true forbidden class");
      if(absent.every(n=>n===1)){if(count!==1)throw Error("failed unique phase");exact++;}
      if(count>absent.reduce((a,b)=>a*b,1))throw Error("fiber upper bound");
      rows+=count;
    }
    if(rows!==P)throw Error("CRT period");
    runs.push({H,cutoff:primes.at(-1),period:P,words:all.size,uniqueFromOmittedClasses:exact});
  }
}
console.log(JSON.stringify({runs,phaseIntervals:runs.reduce((a,r)=>a+r.period,0)},null,2));
