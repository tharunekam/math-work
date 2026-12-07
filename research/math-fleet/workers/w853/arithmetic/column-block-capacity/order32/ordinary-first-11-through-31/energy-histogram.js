"use strict";

// Polynomial coefficient e/2 stores the number of partial words for which
// the fixed energy plus its increasing completion has energy e.
function countEnergies(n,cap,prefixes=[[]]){
 const N=n-1,D=Math.floor(cap/2),full=2**N-1,cache=new Map();
 if(n<2||N>31||!Number.isInteger(cap)||cap<0)throw Error("out of range");
 if(!prefixes.length)return {n,cap,counts:Array(D+1).fill("0"),total:"0",peakMasks:0};
 const length=prefixes[0].length,seen=new Set(),blank=()=>Array(D+1).fill(0n);
 function floor(mask,k){
   let val=cache.get(mask);
   if(val!==undefined)return val;
   let x=k+1,s=0;
   for(let d=1;d<=N;d++)if(!(mask&(1<<(d-1))))s+=(d-x++)**2;
   cache.set(mask,s);return s;
 }
 let layer=new Map();
 for(const p of prefixes){
   if(p.length!==length||seen.has(p.join(",")))throw Error("duplicate or mixed-length prefixes");
   seen.add(p.join(","));
   let E=0,mask=0;for(let k=0;k<p.length;k++){
     const d=p[k],bit=1<<(d-1);if(d<1||d>N||!Number.isInteger(d)||(bit&mask))throw Error("invalid prefix");
     mask|=bit;E+=(k+1-d)**2;
   }
   E+=floor(mask,length);if(E%2)throw Error("odd floor");if(E>cap)continue;
   if(!layer.has(mask))layer.set(mask,blank());layer.get(mask)[E/2]++;
 }
 let peakMasks=layer.size,transitions=0;
 for(let k=length;k<N;k++){
   const next=new Map();
   for(const [mask,poly] of layer){
     const old=floor(mask,k),start=poly.findIndex(x=>x!==0n);
     for(let bits=full^mask;bits;bits&=bits-1){
       const bit=bits&-bits,d=32-Math.clz32(bit),m=mask|bit;
       const delta=((d-k-1)**2+floor(m,k+1)-old)/2;
       if(delta<0||!Number.isInteger(delta))throw Error("nonmonotone completion");
       if(start+delta>D)continue;
       let dst=next.get(m);if(!dst){dst=blank();next.set(m,dst);}
       for(let i=start;i+delta<=D;i++)dst[i+delta]+=poly[i];
       transitions++;
     }
   }
   layer=next;peakMasks=Math.max(peakMasks,layer.size);
 }
 const poly=layer.get(full)||blank();
 return {n,cap,counts:poly.map(String),total:String(poly.reduce((x,y)=>x+y,0n)),peakMasks,transitions};
}
module.exports={countEnergies};
if(require.main===module){
 const n=Number(process.argv[2]||31),cap=Number(process.argv[3]||174);
 console.log(JSON.stringify(countEnergies(n,cap)));
}
