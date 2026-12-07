"use strict";
const {build}=require("./conditional-assignment");
function exactDomain(n,L,fixed,domain){
 const D=domain(n,L,fixed);if(!D)return null;
 const g=build(n,L,fixed),nxt=g.terminal.map(e=>e===L?0:-1),lo=Array(n).fill(n),hi=Array(n).fill(0);lo[0]=0;
 let mapped=Int32Array.from(nxt),terminal=nxt.filter(x=>x===0).length;if(!terminal)return null;if(terminal!==1)throw Error("energy terminal");
 const layers=Array(n);
 for(let i=n-1;i>=1;i--){const {off,edges}=g.layers[i-1],nextMap=new Int32Array(off.length-1).fill(-1),compressed=[],start=[0];let nn=0;
  for(let id=0;id<nextMap.length;id++){const was=compressed.length;
   for(let e=off[id];e<off[id+1];e++){const v=edges[e],j=v%n,t=mapped[(v-j)/n];if(t<0)continue;
     compressed.push(t*n+j);lo[i]=Math.min(lo[i],j);hi[i]=Math.max(hi[i],j);
   }if(compressed.length>was){nextMap[id]=nn++;start.push(compressed.length);}
  }layers[i]={edges:Int32Array.from(compressed),off:Int32Array.from(start)};mapped=nextMap;
 }
 const cache=new Map(),width=layers.reduce((m,x)=>Math.max(m,x?.off.length||0),0)+1,edges=layers.reduce((m,x)=>m+(x?.edges.length||0),0);
 let a=new Float64Array(width),b=new Float64Array(width);
 function lower(c){
  const k=c.join(",");if(cache.has(k))return cache.get(k);const bound=c.reduce((t,x)=>t+Math.abs(x)*n,0);if(!Number.isSafeInteger(bound))return D.lower(c);
  a[0]=0;for(let i=n-1;i>=1;i--){const {off,edges}=layers[i],w=c[i];
   for(let id=0;id+1<off.length;id++){let best=Infinity;for(let e=off[id];e<off[id+1];e++){const v=edges[e],j=v%n,to=(v-j)/n;best=Math.min(best,a[to]+w*j);}b[id]=best;}
   const t=a;a=b;b=t;
  }if(!Number.isSafeInteger(a[0]))throw Error("exact-coordinate bound");cache.set(k,a[0]);return a[0];
 }
 return {...D,lo,hi,lower,upper:c=>-lower(c.map(x=>-x)),edges};
}
module.exports={exactDomain};