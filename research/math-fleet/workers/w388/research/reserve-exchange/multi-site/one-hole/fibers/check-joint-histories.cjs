'use strict';
// Run node check-joint-histories.cjs. Uses ordinary integers on periods <= 30030.
function primeList(x) {
  const result=[];
  for (let n=2;n<=x;n++) {
    let prime=true;
    for(let k=2;k*k<=n;k++) if(n%k===0){prime=false;break;}
    if(prime)result.push(n);
  }
  return result;
}
function firstHits(n, phases, primes, depth) {
  return phases.map(row => primes.filter((p,j)=>n%p===row[j]).slice(0,depth));
}
function multiplicity(hist, phases, primes, depth) {
  let product=1;
  for (let j=0;j<primes.length;j++) {
    const p=primes[j],bad=new Set(),fixed=new Set();
    for (let i=0;i<phases.length;i++) {
      const list=hist[i];
      if(list.includes(p)) fixed.add(phases[i][j]);
      else if(list.length<depth || p<list.at(-1))bad.add(phases[i][j]);
    }
    if(fixed.size>1 || (fixed.size===1 && bad.has([...fixed][0])))return 0;
    product*=fixed.size?1:p-bad.size;
  }
  return product;
}
function transition(phases,primes,depth) {
  let bag=new Map([[JSON.stringify(phases.map(()=>[])),1]]);
  for(let j=0;j<primes.length;j++) {
    const next=new Map(),p=primes[j];
    for(const [key,n] of bag) {
      const hist=JSON.parse(key);
      for(let residue=0;residue<p;residue++) {
        const record=hist.map((h,i)=>h.length<depth && phases[i][j]===residue?[...h,p]:h);
        const k=JSON.stringify(record);
        next.set(k,(next.get(k)||0)+n);
      }
    }
    bag=next;
  }
  return bag;
}
function test(X,t,depth,seed) {
  const primes=primeList(X),P=primes.reduce((a,p)=>a*p,1);
  let s=seed>>>0;
  const phases=[];
  for(let i=0;i<t;i++) phases.push(primes.map((p,j)=>{
    s=(Math.imul(s,1664525)+1013904223)>>>0;
    if(i>0 && (i+j+seed)%4===0)return phases[i-1][j];
    return Math.floor(s/4294967296*p);
  }));
  const direct=new Map();
  for(let n=0;n<P;n++) {
    const key=JSON.stringify(firstHits(n,phases,primes,depth));
    direct.set(key,(direct.get(key)||0)+1);
  }
  const symbolic=transition(phases,primes,depth);
  if(direct.size!==symbolic.size)throw Error('different supports');
  let minimum=P,unique=0;
  for(const [key,v] of direct) {
    if(symbolic.get(key)!==v || multiplicity(JSON.parse(key),phases,primes,depth)!==v)
      throw Error('history count mismatch');
    minimum=Math.min(minimum,v);if(v===1)unique++;
  }
  let pairTests=0;
  for(let i=0;i<t;i++)for(let l=0;l<i;l++) {
    let different=0;
    for(let n=0;n<P;n++){
      const survives=row=>!primes.some((p,j)=>n%p===row[j]);
      if(survives(phases[i])!==survives(phases[l]))different++;
    }
    const units=primes.reduce((a,p)=>a*(p-1),1);
    const shared=primes.reduce((a,p,j)=>a*(p-(phases[i][j]===phases[l][j]?1:2)),1);
    if(different!==2*(units-shared))throw Error('Hamming mismatch');
    pairTests++;
  }
  return {X,t,depth,seed,P,patterns:direct.size,minimum,unique,pairTests};
}
const checks=[];
for(const args of [[7,2,1,10],[7,3,2,152],[11,3,1,46],[11,4,2,89],
                    [13,3,1,48],[13,3,2,94],[13,4,2,879],[13,5,3,1201]])
  checks.push(test(...args));
const result={checks,labeledPositions:checks.reduce((s,c)=>s+c.P,0),
  historyCells:checks.reduce((s,c)=>s+c.patterns,0),
  pairComparisons:checks.reduce((s,c)=>s+c.pairTests,0)};
if(typeof module!=='undefined')module.exports=result;
if(typeof require!=='undefined' && require.main===module)console.log(JSON.stringify(result,null,2));
