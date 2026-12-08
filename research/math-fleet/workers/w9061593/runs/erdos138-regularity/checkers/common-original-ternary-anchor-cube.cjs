"use strict";

function verifyCommonOriginalAnchors() {
  let seed=20261208;
  function random() {
    seed=(Math.imul(1664525,seed)+1013904223)>>>0;
    return seed;
  }
  const ensure=(test,message)=>{if(!test)throw new Error(message);};
  const stats={allFourByFourSubsets:0,applicableFourByFourSubsets:0,fullCubes:0,selectedAxes:0,
    nonconstantSets:0,checkedOriginalAssignments:0,smallestFinalPopulation:Infinity,largestDimension:0};
  function choose(input,N,J,unit) {
    const live=input.reduce((a,x)=>a+x,0), counts=new Uint32Array(J*J);
    let exactMoment=0;
    for(let base=0;base<N;base++) {
      if(Math.floor(base/unit)%J!==0)continue;
      const row=[];
      for(let a=0;a<J;a++)if(input[base+a*unit])row.push(a);
      const u=row.length;
      exactMoment+=u*u*(u-1);
      for(const a of row)for(const b of row)if(a!==b)counts[a*J+b]+=u;
    }
    ensure(counts.reduce((a,x)=>a+x,0)===exactMoment,"distinct-pair incidence");
    let best=0;
    for(let k=1;k<counts.length;k++)if(counts[k]>counts[best])best=k;
    const liveBig=BigInt(live),nBig=BigInt(N);
    const applies=liveBig**3n*BigInt(J)>=2n*nBig**3n;
    if(applies)ensure(2n*BigInt(counts[best])*nBig**2n>=liveBig**3n,"sharp cubic lower bound");
    return {a:Math.floor(best/J),b:best%J,retained:counts[best],applies};
  }
  for(let bits=0;bits<(1<<16);bits++) {
    const input=Uint8Array.from({length:16},(_,i)=>(bits>>>i)&1);
    const cert=choose(input,16,4,1);
    stats.allFourByFourSubsets++;
    if(cert.applies)stats.applicableFourByFourSubsets++;
  }
  for(let n=1;n<=5;n++)for(let round=0;round<5;round++) {
    const J=6,N=J**n,initial=new Uint8Array(N);
    for(let id=0;id<N;id++)initial[id]=Number(round===0||random()%1000>=(n<=2?20+3*round:n===3?8+round:1));
    if(initial.some(x=>!x))stats.nonconstantSets++;
    let current=initial;
    const words=[];
    for(let axis=n-1;axis>=0;axis--) {
      const unit=J**axis, sel=choose(current,N,J,unit);
      ensure(sel.applies,"test case misses quantitative size condition");
      const next=new Uint8Array(N);
      for(let id=0;id<N;id++){const base=id-(Math.floor(id/unit)%J)*unit;
        next[id]=current[id]&&current[base+sel.a*unit]&&current[base+sel.b*unit];}
      ensure(next.reduce((a,v)=>a+v,0)===sel.retained,"wrong chosen population");
      current=next; words.unshift({unit,a:sel.a,b:sel.b});stats.selectedAxes++;
    }
    for(let id=0;id<N;id++)if(current[id]) {
      let sites=[id];
      for(const {unit,a,b} of words) {
        const old=sites;sites=[];
        for(const w of old) {const base=w-(Math.floor(w/unit)%J)*unit;sites.push(w,base+a*unit,base+b*unit);}
      }
      ensure(sites.length===3**n&&sites.every(w=>initial[w]),"missing genuine ternary assignment");
      stats.checkedOriginalAssignments+=sites.length;
    }
    stats.smallestFinalPopulation=Math.min(stats.smallestFinalPopulation,current.reduce((a,v)=>a+v,0));
    stats.largestDimension=Math.max(stats.largestDimension,n);stats.fullCubes++;
  }
  return stats;
}
if(typeof module!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(verifyCommonOriginalAnchors(),null,2)+"\n");
