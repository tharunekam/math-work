import {readFileSync} from 'node:fs';
import {verifyDirect} from '../../../../../direct/verify.mjs';
import {unpackWire} from '../../../../../direct/packed/wire.mjs';
import {expandBank} from '../../../../../direct/packed/permutations.mjs';
export function cachedCost(order,wire,bank,walk){
 const metrics={order,pivots:0,eligible:0,vertices:0,plans:[0,0,0,0],tables:[0,0,0,0],best:[0,0,0,0],optimal:0,strata:{}};
 const count=m=>{let s=0;for(;m;m&=m-1)s++;return s;};
 const members=m=>{const a=[];while(m){const b=m&-m;a.push(31-Math.clz32(b));m-=b;}return a;};
 function pivot(id,u,g,marked,paths){
   metrics.pivots++;const size=g.length,deg=g.map(count);let high=0,near=0;
   for(let v=0;v<size;v++)if(deg[v]>=4)high|=1<<v;
   for(let v=0;v<size;v++)if((marked|high)&(1<<v))near|=g[v];
   let allowed=((1<<size)-1)&~(g[u]|(1<<u));
   let ends=0;for(const path of paths)ends|=(1<<path[0])|(1<<path[order-1]);
   for(let v=0;v<size;v++)if((marked&(1<<v)) || (deg[v]>=3 && (near&(1<<v))) ||
     ((ends&(1<<u))&&v>=order) || ((ends&(1<<v))&&u>=order))allowed&=~(1<<v);
   metrics.eligible+=count(allowed);metrics.vertices+=size;
   const neighbors=g.map(members);
   const layouts=[[[3],[7],[15]],[[3,7],[15]],[[3],[7,15]],[[3,7,15]]];
   const runs=layouts.map(groups=>{
      let visits=0,lookups=0,rest=allowed;
      for(const levels of groups){
       const valid=levels.filter(d=>d<size);if(!valid.length)continue;
       const stop=valid[valid.length-1],flags=valid.reduce((m,n)=>m|(1<<n),0);
       function visit(k,v,used,live){
         visits++;if(flags&(1<<k))live&=~(1<<v);
         if(k===stop||(used&live)===live)return live;
         lookups++;
         for(const w of neighbors[v])if(live&&!(used&(1<<w)))live=visit(k+1,w,used|(1<<w),live);
         return live;
       }
       rest=visit(0,u,1<<u,rest);
      }
      return {visits,lookups,rest};
   });
   if(runs.some(r=>r.rest!==runs[0].rest))throw Error('cycle tests disagree');
   for(let k=0;k<runs.length;k++){metrics.plans[k]+=runs[k].visits;metrics.tables[k]+=runs[k].lookups;}
   const best=runs.reduce((x,y)=>x.visits<=y.visits?x:y);
   metrics.optimal+=best.visits;metrics.best[runs.indexOf(best)]++;
   const baseKey=size+','+Math.min(4,count(allowed))+','+Math.min(4,deg[u]);
   const sides=metrics.strata[baseKey]??=[0,0,0,0];for(let k=0;k<runs.length;k++)sides[k]+=runs[k].visits;

 }
 const actual=walk(order,wire,bank,{reuse(){},pivot});
 if(actual.cycle_queries!==metrics.eligible)throw Error('candidate domain changed');
 return metrics;
}

const orders=[];for(let n=3;n<=21;n++){
 const p=JSON.parse(readFileSync(new URL('../../../../../direct/packed/order'+String(n).padStart(2,'0')+'.json',import.meta.url)));
 const original=cachedCost(n,unpackWire(Buffer.from(p.wire,'base64')),expandBank(n,Buffer.from(p.bank,'base64')),verifyDirect);
 orders.push(original);
}
const expected=JSON.parse(readFileSync(new URL('./partitions.json',import.meta.url)));if(JSON.stringify(orders)!==JSON.stringify(expected.orders))throw Error('frozen original order profiles differ');
console.log(JSON.stringify(orders,null,2));
