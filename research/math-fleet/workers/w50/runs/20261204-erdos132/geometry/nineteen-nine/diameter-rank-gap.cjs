'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
function classify(i,sig){
 const D=graphOrbits(10,9,11)[i],adj=Array(10).fill(0);for(const [a,b]of D){adj[a]|=1<<b;adj[b]|=1<<a;}
 return classifyWithAdj(adj,sig);
}
function classifyWithAdj(adj,sig){
 const triples=sig?sig.split('/').map(t=>t.split(':').map(Number)):[];
 const outputs=new Set(triples.map(([a])=>a));
 const separates=e=>{const a=Math.floor(e/10),b=e%10,other=~((1<<a)|(1<<b));return ((adj[a]^adj[b])&other)!==0;};
 for(const [x,y,z] of triples)if(separates(x)&&(outputs.has(y)||outputs.has(z)))return 'rank-gap-chain';
 return 'unresolved';
}
module.exports={classify,classifyWithAdj};
