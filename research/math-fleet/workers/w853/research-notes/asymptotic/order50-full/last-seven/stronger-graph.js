"use strict";
function open(read,toolsModule){
 const mod=src=>{const m={exports:{}};new Function('module',src)(m);return m.exports;},N=mod(read('order50-graph.js')).open(read),A=N.core.A,n=50;
 const O=JSON.parse(read('inputs/graph-sources-and-inputs.json')),kk=Object.keys(O).find(k=>k.endsWith('tangent-references53.js')),gg=Object.keys(O).find(k=>k.endsWith('four-block-certificate.js'));
 O[kk]=O[kk].replace('function plane(f){const t=M.exports.makeTangent(f,groups,','function plane(f,partition=groups){const t=M.exports.makeTangent(f,partition,');
 O[gg]=mod(read('stronger-block-KL.js')).improve(O[gg]);
 const G=mod(read('fixed/graph-features.js')).factory(A,N.core.d,O,N.core.eng);const visitWord=f=>f.flatMap((v,i)=>i===v?[]:[i,v]);
 function refs(existing,additional){return existing.map((c,i)=>{const f=c.f||c,z=G.t.plane(f,i<22?[11,6,8,8,6,11]:[15,2,8,8,2,15]);return {base:z.base,cost:z.cost};}).concat(additional||[]);}
 function close(L,words){const target=1000000000n*BigInt(L),factor=256n*2500n,moves=words.map(f=>f.flatMap((v,i)=>i===v?[]:[[i,v]]));let todo=words.map((_,i)=>i),floor=null,planes=[];
  const partitions=[[15,2,8,8,2,15],[11,6,8,8,6,11],[8,9,8,8,17],[9,7,9,9,7,9]];
  while(todo.length){const i=todo[0];let z=null,h=0;
   for(;h<partitions.length;h++){const a=G.t.plane(words[i],partitions[h]),v=moves[i].reduce((s,[j,k])=>s+a.cost[j][k],a.base);if(!Number.isSafeInteger(v))throw Error('tangent integer');if(BigInt(v)*factor>target){z=a;break;}}
   if(!z)return {success:false,unresolved:todo.length,witness:visitWord(words[i]),covered:words.length-todo.length,planes};
   const max=z.cost.reduce((v,r)=>Math.max(v,...r.map(Math.abs)),0);if(!Number.isSafeInteger(Math.abs(z.base)+50*max))throw Error('unsafe path score');
   let lo=Infinity,worst=-1;const next=[];for(const j of todo){const v=moves[j].reduce((s,[d,k])=>s+z.cost[d][k],z.base);if(BigInt(v)*factor<=target){next.push(j);continue;}if(v<lo){lo=v;worst=j;}}
   if(worst<0||factor*z.lower(words[worst])<=BigInt(L)*z.scale)throw Error('exact tangent crosscheck');
   planes.push([i,h,todo.length-next.length,lo]);floor=floor===null?lo:Math.min(floor,lo);todo=next;
  }return {success:true,L,leaves:words.length,planes,minimumBillionths:floor};
 }
 return {N,G,refs,close};
}
module.exports={open};