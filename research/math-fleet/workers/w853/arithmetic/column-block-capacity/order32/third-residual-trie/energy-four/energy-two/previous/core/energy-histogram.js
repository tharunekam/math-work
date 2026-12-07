"use strict";
// Propagate by the increase in the energy of the increasing completion.
function countEnergies(n,cap,prefixes=[[]]){
 const N=n-1,D=Math.floor(cap/2),full=2**N-1,cache=new Map();if(n<2||N>31||!Number.isInteger(cap)||cap<0)throw Error("range");
 const length=prefixes[0].length,blank=()=>Array(D+1).fill(0n),seen=new Set();
 function floor(mask,k){if(cache.has(mask))return cache.get(mask);let j=k+1,r=0;for(let d=1;d<=N;d++)if(!(mask&(1<<(d-1))))r+=(d-j++)**2;cache.set(mask,r);return r;}
 let layer=new Map();for(const p of prefixes){if(p.length!==length||seen.has(p.join(",")))throw Error("invalid mixed or duplicate prefix");seen.add(p.join(","));
  let E=0,mask=0;for(let i=0;i<p.length;i++){const d=p[i],bit=1<<(d-1);if(!Number.isInteger(d)||d<1||d>N||mask&bit)throw Error("bad band");mask|=bit;E+=(d-i-1)**2;}
  E+=floor(mask,length);if(E%2)throw Error("odd energy");if(E>cap)continue;if(!layer.has(mask))layer.set(mask,blank());layer.get(mask)[E/2]++;}
 for(let k=length;k<N;k++){const next=new Map();for(const [mask,poly] of layer){const old=floor(mask,k),start=poly.findIndex(x=>x!==0n);
  for(let u=full^mask;u;u&=u-1){const bit=u&-u,d=32-Math.clz32(bit),m=mask|bit,inc=((d-k-1)**2+floor(m,k+1)-old)/2;
   if(!Number.isInteger(inc)||inc<0)throw Error("bad increment");if(inc+start>D)continue;let dst=next.get(m);if(!dst){dst=blank();next.set(m,dst);}for(let i=start;i+inc<=D;i++)dst[i+inc]+=poly[i];}}
  layer=next;}
 const p=layer.get(full)||blank();return {counts:p.map(String),total:String(p.reduce((a,b)=>a+b,0n))};
}
module.exports={countEnergies};