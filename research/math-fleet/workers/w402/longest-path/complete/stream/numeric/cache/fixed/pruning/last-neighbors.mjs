import {readFileSync} from 'node:fs';
import {verifyDirect} from '../../../../../direct/verify.mjs';
import {unpackWire} from '../../../../../direct/packed/wire.mjs';
import {expandBank} from '../../../../../direct/packed/permutations.mjs';
export function cachedCost(order,wire,bank,walk){
 const metrics={order,pivots:0,eligible:0,vertices:0,retained:0,depths:Array(16).fill(0),maskClosures:0};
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
   const rows=g.map(members), usedRows=new Set();
   const hits=new Array(16).fill(0), last=new Array(16).fill(0);
   function search(depth,v,used,live){
     hits[depth]++;
     if(depth===0)return live&~(1<<v);
     if((used&live)===live)return live;
     if(depth===1){last[depth]++;return live&(~g[v]|used);}
     for(const w of rows[v])if(live&&!(used&(1<<w)))live=search(depth-1,w,used|(1<<w),live);
     return live;
   }
   for(const d of [3,7,15])if(d<size)allowed=search(d,u,1<<u,allowed);
   metrics.retained+=count(allowed);
   for(let k=0;k<16;k++){metrics.depths[k]+=hits[k];metrics.maskClosures+=last[k];}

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
const expected=JSON.parse(readFileSync(new URL('./last-neighbors.json',import.meta.url)));if(JSON.stringify(orders)!==JSON.stringify(expected.orders))throw Error('frozen original order profiles differ');
console.log(JSON.stringify(orders,null,2));
