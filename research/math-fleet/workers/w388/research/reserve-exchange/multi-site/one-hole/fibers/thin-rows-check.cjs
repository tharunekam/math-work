"use strict";
// Exhaustive residue choices with optional thinning to one uniformly credited label.
function check(sites,primes) {
  const t=sites.length, rows=[];
  for(const p of primes) {
    const buckets=Array.from({length:p},()=>[]);
    sites.forEach((v,i)=>buckets[v%p].push(i));
    const mult=Math.max(1,...buckets.map(a=>a.length));
    const micro=p*mult;
    const mass=new Map();
    for(const group of buckets)for(let copy=0;copy<mult;copy++){
      const mask=group.reduce((n,i)=>n+(1<<i),0),lab=group[copy]??-1;
      if(lab>=0&&!(mask>>lab&1))throw Error("nonhit credited");
      const key=mask+":"+(lab+1);mass.set(key,1+(mass.get(key)||0));
    }
    rows.push({p,micro,mass:[...mass].map(([key,n])=>[...key.split(":").map(Number),n])});
  }
  let actual=0,credited=0,unique=0,phases=0;
  const all=(1<<t)-1;
  function rec(i,seen,billed,double,multiplicity){
    if(i===rows.length){
      phases+=multiplicity;if(seen===all)actual+=multiplicity;if(billed===all)credited+=multiplicity;
      if(billed===all&&!double)unique+=multiplicity;return;
    }
    for(const [hits,num,count] of rows[i].mass){
      const mask=num?1<<(num-1):0;
      rec(i+1,seen|hits,billed|mask,double||!!(mask&billed),multiplicity*count);
    }
  }
  rec(0,0,0,false,1);
  let sum=0; const used=new Set();
  function injections(i){
    if(i===t){
      sum+=rows.reduce((v,r,j)=>v*(used.has(j)?1:r.micro-t),1);return;
    }
    for(let j=0;j<rows.length;j++)if(!used.has(j)){used.add(j);injections(i+1);used.delete(j);}
  }
  injections(0);
  if(phaseProduct()!==phases||sum!==unique||unique>credited||credited>actual)throw Error("mass comparison");
  function phaseProduct(){return rows.reduce((v,r)=>v*r.micro,1);}
  let bound=1,lambda=rows.reduce((s,r)=>s+1/r.micro,0),beta=Math.max(...rows.map(r=>1/r.micro));
  for(const r of rows)bound*=1-t/r.micro;
  for(let i=0;i<t;i++)bound*=Math.max(0,lambda-i*beta);
  if(bound>unique/phases+1e-13)throw Error("sequential lower bound");
  return {phases,actual,credited,unique,collisionRows:rows.filter(r=>r.micro>r.p).length};
}
const primeSets=[[3,5,7],[3,5,7,11],[5,7,11,13]],siteSets=[[1,3],[0,6],[0,2,8],[1,7,13],[0,2,4,10],[0,4,10,14]];
const results=siteSets.flatMap(s=>primeSets.map(p=>check(s,p)));
console.log(JSON.stringify({cases:results.length,microstateAssignments:results.reduce((a,v)=>a+v.phases,0),
  singleHitInjectionWitnesses:results.reduce((a,v)=>a+v.unique,0),actualCoverageHistories:results.reduce((a,v)=>a+v.actual,0),
  rowsWithResidueCollisions:results.reduce((a,v)=>a+v.collisionRows,0),
  arithmetic:"All full-coverage, credited-coverage and ordered-injection counts are integers; the agreement of the singleton-injection count is exact. The final lower-bound evaluation uses floating point."},null,2));
