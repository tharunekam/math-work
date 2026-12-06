"use strict";
function floorCompletion(i,n,r,mask) {
  let next=i,energy=0;
  for(let c=Math.max(1,i-r);c<=Math.min(n,i+r-1);c++){
    if((mask&(1<<(c-i+r)))===0){energy+=(c-next)**2;next++;}
  }
  return energy;
}
function visit(order,L,callback) {
  const n=order-1;
  if(!Number.isInteger(L)||L<2||L%2)throw Error("positive even energy");
  let r=0;while((r+1)*(r+2)<=L)r++;
  if(2*r+1>30)throw Error("bitset width");
  const scale=L+1,initial=((1<<r)-1)*scale;
  let keys=[initial],stats={states:0,transitions:0,peak:1};
  for(let i=1;i<=n;i++){
    const ids=new Map(),next=[],floors=new Map(),edges=[];
    for(let id=0;id<keys.length;id++){
      const e=keys[id]%scale,mask=(keys[id]-e)/scale;
      for(let j=Math.max(1,i-r);j<=Math.min(n,i+r);j++){
        const h=1<<(j-i+r);if(mask&h)continue;
        const used=mask|h;if(!(used&1))continue;const m=used>>>1;
        const E=e+(j-i)**2;if(E>L)continue;
        if(!floors.has(m))floors.set(m,floorCompletion(i+1,n,r,m));
        if(E+floors.get(m)>L)continue;
        if(i===n&&E!==L)continue;
        const k=m*scale+E;let dst=ids.get(k);
        if(dst===undefined){dst=next.length;ids.set(k,dst);next.push(k);}
        edges.push(id,dst,j);
      }
    }
    if(callback)callback(i,keys,next,edges);
    stats.peak=Math.max(stats.peak,next.length);stats.states+=next.length;stats.transitions+=edges.length/3;keys=next;
  }
  stats.terminals=keys.length;return stats;
}
function maximize(order,L,edgeFunctions) {
 const size=edgeFunctions.length,neg=-Infinity,n=order-1,limit=Number.MAX_SAFE_INTEGER/n;
 const cost=Array.from({length:n+1},(_,i)=>Array.from({length:n+1},(_,j)=>{
   if(!i||!j||(j-i)**2+Math.abs(j-i)>L)return null;
   const a=edgeFunctions.map(f=>Number(f(i,j)));
   if(a.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>limit))throw Error("unsafe intermediate");
   return a;
 }));
 let values=new Float64Array(size);
 const stats=visit(order,L,(i,current,next,edges)=>{
   const v=new Float64Array(next.length*size);v.fill(neg);
   for(let e=0;e<edges.length;e+=3){
     const src=edges[e]*size,dst=edges[e+1]*size,c=cost[i][edges[e+2]];
     for(let k=0;k<size;k++){const t=values[src+k]+c[k];if(t>v[dst+k])v[dst+k]=t;}
   }
   values=v;
 });
 if(stats.terminals!==1||values.length!==size||Array.from(values).some(x=>!Number.isSafeInteger(x)))throw Error("empty exact-energy domain");
 return {stats,best:Array.from(values,x=>BigInt(x))};
}
module.exports={visit,maximize};
if(require.main===module)console.log(JSON.stringify(visit(+process.argv[2],+process.argv[3])));
