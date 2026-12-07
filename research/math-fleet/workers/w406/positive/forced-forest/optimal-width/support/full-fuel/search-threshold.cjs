"use strict";
function build(ceiling, maxDepth=46, budget=2) {
  const bound=ceiling;
  // Every nonempty one-factor recipe has a unique previous token:
  // the part of p+1 remaining after all twos and threes are removed.
  const seed=[13,19,31,43];
  const initial={n:1n,d:1n,ps:[]};
  const children=new Map(), primality=new Map();
  // The sieve contains every prime at or below sqrt(bound).
  const cutoff=Math.floor(Math.sqrt(bound))+1, mark=new Uint8Array(cutoff+1), divs=[];
  for(let d=2;d<=cutoff;d++)if(!mark[d]){divs.push(d);for(let k=d*d;k<=cutoff;k+=d)mark[k]=1}
  function prime(p) {
    if(primality.has(p))return primality.get(p);
    let ok=p>=2;
    for(const d of divs){if(d*d>p)break;if(p%d===0){ok=false;break}}
    primality.set(p,ok);return ok;
  }
  function improve(map,depth,cost,record) {
    if(depth>maxDepth||cost>budget)return;
    const key=depth*3+cost,old=map.get(key);
    if(!old||record.n*old.d<old.n*record.d)map.set(key,record);
  }
  function candidates(q) {
    if(children.has(q))return children.get(q);
    const kids=[];
    for(let j=0,m=q;j<=budget;j++,m*=3)
      for(let product=2*m;product<=bound+1;product*=2){
        const p=product-1;
        if(p>43&&p>q&&prime(p))kids.push([p,j]);
      }
    children.set(q,kids);
    return kids;
  }
  function include(p,tail){return {n:BigInt(p+1)*tail.n,d:BigInt(p)*tail.d,ps:[p,...tail.ps]}}
  function query(limit) {
  const known=new Map();
  function after(q) {
    if(known.has(q))return known.get(q);
    const out=new Map([[0,initial]]);
    for(const [p,j] of candidates(q))if(p<=limit)for(const [key,t] of after(p)){
      improve(out,1+Math.floor(key/3),j+key%3,include(p,t));
    }
    known.set(q,out);
    return out;
  }
  // Keep the exact least Euler product for every depth / total-three pair.
  let combined=new Map([[0,initial]]);
  function merge(options){
    const newTable=new Map();
    for(const [ka,a] of combined)for(const [kb,b] of options){
      const dep=Math.floor(ka/3)+Math.floor(kb/3),c=ka%3+kb%3;
      if(dep<=maxDepth&&c<=budget)
        improve(newTable,dep,c,{n:a.n*b.n,d:a.d*b.d,ps:a.ps.concat(b.ps)});
    }
    combined=newTable;
  }
  for(const p of seed)merge(after(p));
  for(const [p,cost] of candidates(1)){
    if(p>limit)continue;
    const options=new Map([[0,initial]]);
    for(const [key,tail] of after(p))improve(options,1+Math.floor(key/3),cost+key%3,include(p,tail));
    merge(options);
  }
  let bestDepth=0,best=null;
  for(const [k,t] of combined) {
    if(8388608n*t.n>=8889777n*t.d)continue;
    const depth=Math.floor(k/3);
    if(depth>bestDepth||depth===bestDepth&&(!best||t.n*best.d<best.n*t.d))
       {bestDepth=depth;best=t}
  }
  return {bound:limit,bestDepth,reachableNodes:known.size,primalityQueries:primality.size,
    ps:best.ps.slice().sort((a,b)=>a-b),n:String(best.n),d:String(best.d)};
  }
  return {query, candidatePrimes:()=>[...children.keys()].filter(p=>p>43).sort((a,b)=>a-b)};
}

if (require.main===module) {
  const ceiling=2**38, forest=build(ceiling);
  if(forest.query(ceiling).bestDepth!==46)throw Error("Initial ceiling too small");
  const primes=forest.candidatePrimes();
  let lo=-1,hi=primes.length-1;
  const observations=[];
  while(hi>lo+1){
    const mid=(lo+hi)>>1, bound=primes[mid], response=forest.query(bound);
    observations.push([bound,response.bestDepth]);
    if(response.bestDepth===46)hi=mid;else lo=mid;
  }
  console.log(JSON.stringify({ceiling,candidate_nodes:primes.length,exact_minimum:primes[hi],
    before:forest.query(primes[hi]-1),at:forest.query(primes[hi]),stages:observations},null,2));
}
