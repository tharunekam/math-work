import assert from "node:assert/strict";
function tripleCertificate(rowIndices,parity,ceiling,budget,cut=401){
 const F=[0n,1n];while(F.length<=Math.max(ceiling,...rowIndices))F.push(F.at(-1)+F.at(-2));
 const shifts=[...new Set(rowIndices.flatMap(s=>F.slice(2,ceiling+1).filter(y=>Number((F[s]+y)%2n)!==parity&&((F[s]|y)&1n)).map(y=>F[s]+y*y)))].sort((a,b)=>a<b?-1:1);
 const bits=shifts.map((_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(shifts.length))-1n;
 const count=x=>{let n=0;while(x){x&=x-1n;n++}return n},gcd=(x,y)=>{while(y){const r=x%y;x=y;y=r}return x};
 const primes=[],groups=[];
 for(let n=2;n<=cut;n++)if(!primes.some(p=>BigInt(n)%p===0n)){
   const p=BigInt(n);primes.push(p);if(n===2)continue;
   const col=new Map();for(let i=0;i<shifts.length;i++){const v=shifts[i]%p;col.set(v,(col.get(v)??0n)|bits[i])}
   const bins=[...col].map(([r,m])=>[String(r),m,count(m)]).filter(z=>z[2]>2);
   if(bins.length)groups.push({q:String(p),bins});
 }
 const clear=d=>{for(const p of primes)while(d%p===0n)d/=p;return d};
 const differences=shifts.map((h,i)=>shifts.map((j,k)=>i===k?0n:i<k?clear(j-h):0n));
 const wild=new Set();let gcds=0;
 for(let i=0;i<shifts.length;i++){
   const tail=differences[i],candidates=new Set();
   for(let j=i+1;j<shifts.length;j++)if(tail[j]>1n)for(let k=j+1;k<shifts.length;k++)if(tail[k]>1n){const d=gcd(tail[j],tail[k]);if(d>1n)candidates.add(d);}
   for(const d of candidates){gcds++;let m=bits[i];for(let j=i+1;j<shifts.length;j++)if(gcd(tail[j],d)>1n)m|=bits[j];wild.add(m);}
 }
 const sorted=[...wild].map(m=>[m,count(m)]).sort((a,b)=>b[1]-a[1]),kept=[];
 for(const [m,size] of sorted)if(!kept.some(h=>(m&~h)===0n)){kept.push(m);groups.push({q:"wild",bins:[["",m,size]]})}
  let nodes=0,cutoffs=0;const used=new Set();let answer=null;
  function visit(mask,remaining,left,path){
    nodes++;const total=count(mask);if(total<=2*left){answer={path,uncovered:shifts.filter((x,i)=>mask&bits[i]).map(String),freePairs:left};return true}
    if(!left||!remaining.length)return false;
    const active=[];
    for(const g of remaining){const bins=[];let max=2;
      for(const [r,m,sz]of g.bins){const hit=m&mask,c=count(hit);if(c>2){bins.push([r,hit,c]);max=Math.max(c,max)}}
      if(bins.length)active.push({q:g.q,ref:g,bins,cap:max});
    }
    if(!active.length)return false;
    active.sort((a,b)=>b.cap-a.cap||a.bins.length-b.bins.length);
    const top=active.slice(0,left).reduce((a,o)=>a+o.cap-2,2*left);
    if(top<total){cutoffs++;return false}
    const o=active[0],rest=active.slice(1).map(x=>x.ref);
    const next=active[left]?.cap??2;
    const add=top-o.cap;
    for(const [r,hit,c]of o.bins.sort((a,b)=>b[2]-a[2])){
      if(c+add<total)break;
      if(visit(mask&~hit,rest,left-1,[...path,[o.q,r,c]]))return true;
    }
    return add+next>=total && visit(mask,rest,left,path);
  }
  return {feasible:visit(full,groups,budget,[]),answer,nodes,cutoffs,groups:groups.length,shifts:shifts.length};
}
const result=tripleCertificate([2,4,5],1,80,10);
assert.deepEqual(result,{"feasible":false,"answer":null,"nodes":233138,"cutoffs":148902,"groups":786,"shifts":159});
console.log(JSON.stringify(result));
