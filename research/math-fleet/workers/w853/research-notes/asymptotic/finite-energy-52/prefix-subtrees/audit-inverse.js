"use strict";
const fs=require("node:fs"),{domain,compare}=require("./quota-prefix"),{anchor}=require("./anchors"),path=require("node:path"),root=process.env.W853_ROOT||path.resolve(__dirname,"../../../.."),log=require(path.join(root,"arithmetic/column-block-capacity/tangent")).logBounds,visit=require(path.join(root,"research-notes/asymptotic/finite-energy-55-57/exact-energy-path")).visit;
function count(n,L,fixed){
 let ways=[1n];const chosen=new Map(fixed);
 visit(n,L,(d,cur,next,edges)=>{const v=Array(next.length).fill(0n);for(let t=0;t<edges.length;t+=3)if(!chosen.has(d)||edges[t+2]===chosen.get(d))v[edges[t+1]]+=ways[edges[t]];ways=v;});
 return ways.reduce((s,t)=>s+t,0n);
}
function buildFamily(n,positions){
 const f=Array(n).fill(null);f[0]=0;const fixed=positions.map((d,h)=>[d,h+1]);
 for(const [d,j] of fixed){if(f[d]!==null)throw Error("duplicate position");f[d]=j;}
 const remaining=Array.from({length:n},(_,i)=>i).filter(j=>j>positions.length);let h=0;
 for(let d=0;d<n;d++)if(f[d]===null)f[d]=remaining[h++];return {fixed,profile:f};
}
function run(n,positions,energies){
 const {fixed,profile}=buildFamily(n,positions),reference=anchor(n,profile),rows=[];
 for(let L of energies){const dom=domain(n,L,fixed);if(!dom)continue;
  const b=compare(reference,dom,log);if(b.strict){const num=count(n,L,fixed);if(num)rows.push({L,logLower:b.lower,count:String(num)});}
 }
 return {n,inversePrefix:positions,profile,unit:1000000000,rows};
}
module.exports={run,buildFamily,count};
if(require.main===module){const [n,lo,hi,...f]=process.argv.slice(2).map(Number);console.log(JSON.stringify(run(n,f,Array.from({length:(hi-lo)/2+1},(_,i)=>lo+2*i)),null,2));}
