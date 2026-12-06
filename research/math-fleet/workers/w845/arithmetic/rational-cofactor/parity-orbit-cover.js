"use strict";
const {divisors,totient}=require("./parity-spectrum");
function cover(T,orders){
 const primes=[2,3,5,7],ds=divisors(T),cost=ds.map(totient);
 const exps=ds.map(n=>primes.map(p=>{let x=n,e=0;while(x%p===0){x/=p;e++;}return e;}));
 const mask=ds.map((_,i)=>1n<<BigInt(i));
 const need=orders.filter(q=>q.present).map(q=>ds.indexOf(q.order));
 const required=[[1,21],[3,4],[5,1],[7,1],[9,1]];
 const classes=required.map(([m,min])=>({m,min,indices:ds.map((n,i)=>[n,i]).filter(([n])=>{let k=n;while(k%2===0)k/=2;return k===m;}).map(([,i])=>i),phi:totient(m)}));
 const target=need.reduce((a,j)=>a|mask[j],0n),pairs=[],by=ds.map(()=>[]);
 for(let i=0;i<ds.length;i++)for(let j=i;j<ds.length;j++){
  let hits=0n;
  for(const k of need){
   const allowed=primes.every((p,v)=>{let a=exps[i][v],b=exps[j][v],c=exps[k][v];
    return a!==b ? c===Math.max(a,b) : c<=a && !(p===2&&a>0&&c===a);});
   if(allowed)hits|=mask[k];
  }
  if(!hits)continue;
  const q={i,j,bits:mask[i]|mask[j],hits,cost:cost[i]+(i===j?0:cost[j])};pairs.push(q);
  for(const k of need)if(hits&mask[k])by[k].push(q);
 }
 function decide(K,cap=Infinity){
  let nodes=0,cut=false,solution=null;const seen=new Set();
  let smallestLeft=need.length;
  function search(active,paid,covers){
   if(solution||cut)return;
   if(++nodes>cap){cut=true;return;}
   
   if(seen.has(active))return;seen.add(active);
   let best=null,classOptions=null,owed=0;
   for(const c of classes){
    const present=c.indices.reduce((v,i)=>v+((active&mask[i])?cost[i]/c.phi:0),0);
    if(present>=c.min)continue;
    owed+=(c.min-present)*c.phi;
    const options=c.indices.filter(i=>!(active&mask[i])&&cost[i]+paid<=K).map(i=>[{i,j:i,bits:mask[i],hits:0n,cost:cost[i]},cost[i]]);
    if(!options.length)return;
    if(!classOptions||options.length<classOptions.length)classOptions=options;
   }
   if(paid+owed>K)return;
   if(covers===target){if(!classOptions){solution=ds.filter((_,i)=>active&mask[i]);return;}best=classOptions;}

   for(const k of need)if(!(covers&mask[k])){
    const choices=[];
    for(const p of by[k]){
     const extra=p.cost-((active&mask[p.i])?cost[p.i]:0)-((p.j!==p.i&&(active&mask[p.j]))?cost[p.j]:0);
     if(extra+paid<=K)choices.push([p,extra]);
    }
    if(choices.length===0)return;
    if(!best||choices.length<best.length)best=choices;
   }
   best.sort((u,v)=>u[1]-v[1]);
   for(const [p,delta] of best){
    const next=active|p.bits;let added=p.hits;
    for(const z of pairs)if((next&z.bits)===z.bits)added|=z.hits;
    search(next,paid+delta,covers|added);if(solution||cut)return;
   }
  }
  search(0n,0,0n);return {K,nodes,explored:seen.size,complete:!cut,solution,cost:solution&&solution.reduce((v,n)=>v+totient(n),0)};
 }
 return {decide,ds,cost,need,pairCount:pairs.length};
}
module.exports={cover};