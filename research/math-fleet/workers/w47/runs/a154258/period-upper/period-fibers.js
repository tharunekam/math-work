"use strict";
const {universe}=require("./period-universe.js");

function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function add(x,y){
 const a=x[0]*y[1]+y[0]*x[1],b=x[1]*y[1],g=gcd(a,b);
 return [a/g,b/g];
}
function peak(row, g, parity) {
 const p=BigInt(row.p),T=row.t,fs=[],squares=[];
 let x=0n,y=1n;
 for(let i=0;i<T;i++){fs.push(x);squares.push(x*x%p);[x,y]=[y,(x+y)%p];}
 if(x!==0n||y!==1n)throw Error("wrong Fibonacci period");
 let bound=0;
 for(let a=0;a<g;a++)for(let b=0;b<g;b++){
  if(g%3===0){
   const oddS=a%3!==0,oddT=b%3!==0;
   if((!oddS&&!oddT)||(Number(oddS)+Number(oddT))%2===parity)continue;
  }
  const hist=new Map;
  for(let i=a;i<T;i+=g)for(let j=b;j<T;j+=g){
   const residue=(fs[i]+squares[j])%p,k=1+(hist.get(residue)||0);
   hist.set(residue,k);if(k>bound)bound=k;
  }
 }
 const n=BigInt(bound),d=BigInt(T/g)**2n,h=gcd(n,d);
 return [n/h,d/h];
}
function shrink(rows,parity){
 const cache=new Map(),layers=[];
 let active=rows.slice();
 for(;;){
  let best=null;
  const factors=new Set(active.flatMap(r=>Object.keys(r.fs).map(Number)));
  for(const q of factors){
   const hi=Math.max(...active.map(r=>r.fs[q]||0));
   for(let j=q===2||q===3?2:1;j<=hi;j++){
    const out=active.filter(r=>(r.fs[q]||0)<j),group=active.filter(r=>(r.fs[q]||0)>=j);
    const stride=out.reduce((s,r)=>s/gcd(s,BigInt(r.t))*BigInt(r.t),6n);
    let cost=[0n,1n];const terms=[];
    for(const row of group){
     const g=Number(gcd(BigInt(row.t),stride)),key=row.p+","+g;
     if(!cache.has(key))cache.set(key,peak(row,g,parity));
     const term=cache.get(key);terms.push({p:row.p,period:row.t,g,reduced_fraction:term.map(String)});cost=add(cost,term);
     if(cost[0]>=cost[1])break;
    }
    if(cost[0]>=cost[1])continue;
    if(!best||cost[0]*best.cost[1]<best.cost[0]*cost[1]){
     best={q,j,out,cost,terms,stride};
    }
   }
  }
  if(!best)return {core:active,layers};
  layers.push({q:best.q,j:best.j,stride:String(best.stride),cost:best.cost.map(String),primes:best.terms});
  active=best.out;
 }
}
module.exports={shrink,peak};
