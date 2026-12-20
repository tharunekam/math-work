// Directly enumerate prime residue choices, then independently enumerate categorical histories.
"use strict";
function entropy(counts,total) {
  let h=0;
  for(const n of counts) if(n){const x=n/total;h-=x*Math.log(x);}
  return h;
}
function check(labels,primes,mask) {
  const t=labels.length;
  const thresholds=primes.map((p,i)=>i).filter(i=>mask>>i&1);
  const f=Array(primes.length+1).fill(0); let alive=1;
  primes.forEach((p,i)=>{f[i]=alive/p;alive*=1-1/p;}); f[primes.length]=alive;
  const classes=primes.map((_,i)=>thresholds.filter(j=>j<i).length).concat(thresholds.length);
  const pi=Array(thresholds.length+1).fill(0); f.forEach((x,i)=>pi[classes[i]]+=x);
  const full=new Map(), coarse=new Map();
  const total=primes.reduce((a,b)=>a*b,1); let enumerated=0;
  function enumerate(i,first) {
    if(i===primes.length){
      const key=first.join(","), small=first.map(v=>classes[v]).join(",");
      full.set(key,(full.get(key)||0)+1);coarse.set(small,(coarse.get(small)||0)+1);enumerated++;return;
    }
    for(let a=0;a<primes[i];a++){
      const next=first.slice();
      for(let j=0;j<t;j++) if(next[j]===primes.length&&labels[j]%primes[i]===a) next[j]=i;
      enumerate(i+1,next);
    }
  }
  enumerate(0,Array(t).fill(primes.length));
  if(enumerated!==total)throw Error("wrong CRT denominator");
  let fullKL=0,coarseKL=0,local=0;
  for(const [key,count] of full){
    const word=key.split(",").map(Number); let history=1;
    for(let i=0;i<primes.length;i++){
      const deaths=word.filter(d=>d===i).length;
      const survivors=word.filter(d=>d>=i).length, p=primes[i];
      if(deaths>1)throw Error("multiple genuine deaths");
      history*=deaths?1:p-survivors;
      const x=survivors/p;
      local+=count/total*((1-x)*Math.log1p(-x)-survivors*(1-1/p)*Math.log1p(-1/p));
    }
    if(history!==count)throw Error("bad exact full-history count");
    const prob=count/total;
    fullKL+=prob*Math.log(prob/word.reduce((s,i)=>s*f[i],1));
  }
  for(const [key,count] of coarse) {
    const word=key.split(",").map(Number), prob=count/total;
    coarseKL+=prob*Math.log(prob/word.reduce((s,i)=>s*pi[i],1));
  }
  const coarseH=entropy(coarse.values(),total),fullH=entropy(full.values(),total);
  const err=Math.max(Math.abs(fullKL-local),Math.abs(fullKL+fullH-t*entropy(f,1)),
                     Math.abs(coarseKL+coarseH-t*entropy(pi,1)),coarseKL-fullKL,-coarseKL);
  if(err>1e-11)throw Error("entropy divergence identity");
  return {histories:full.size,coarse:coarse.size,phases:total,rows:primes.length,labels:t,mask,error:err,fullKL,coarseKL};
}
const rows=[];
for(const primes of [[7,11],[7,11,13],[11,13,17]])for(const labels of [[1],[0,2],[1,3,5],[0,2,4,6]])
  for(let mask=1;mask<2**primes.length;mask++)rows.push(check(labels,primes,mask));
console.log(JSON.stringify({cases:rows.length,checkedCRTPhaseAssignments:rows.reduce((s,r)=>s+r.phases,0),
  checkedCompleteLabelHistories:rows.reduce((s,r)=>s+r.histories,0),largestFloatingError:Math.max(...rows.map(r=>r.error)),
  minFullKL:Math.min(...rows.map(r=>r.fullKL)),maxFullKL:Math.max(...rows.map(r=>r.fullKL)),
  integerCheck:"Full labelled history phase counts equal the independent survivor/death recurrence in every case.",
  floatingCheck:"Full and coarsened entropy losses equal KL, coarsening never increases KL, full KL equals summed local loss."},null,2));
