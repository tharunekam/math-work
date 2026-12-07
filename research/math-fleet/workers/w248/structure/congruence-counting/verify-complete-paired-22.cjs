'use strict';
const path=require('node:path'),fs=require('node:fs');
const {pieces}=require('./verify-paired-22.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
function lower(){
 const data=[{closedMax:41},...[4,8,12].map(rootState=>({closedMin:42,closedMax:42,rootState}))].map(opts=>{
   const r=enumerateCandidates(22,false,opts);
   if(r.both||r.valid||r.mp+1>=1025||r.mtr+2>=1025)throw Error('unresolved lower branch');
   return {opts,rooted:r.count,classes:r.unique,exposed:r.exposed,rotTranslation:r.both};
 });
 return data;
}
function upper(){
 const bins=pieces(22,43),rows=[];
 for(const [i,b] of bins.entries()){
   const q=JSON.parse(fs.readFileSync(path.join(__dirname,'paired-22-verified','shard-'+i+'.json'),'utf8'));
   if(q.index!==i||q.K!==22||q.goal!==43||q.rootState!==b.state||q.expected!==b.n||q.unresolved.length||q.withST!==0||q.rootGenerated<q.rootExposed||q.expected<q.rootGenerated||q.withS>q.rootExposed)throw Error('invalid shard '+i);
   rows.push(q);
 }
 const sums=keys=>Object.fromEntries(keys.map(k=>[k,rows.reduce((a,x)=>a+x[k],0)]));
 const result=sums(['expected','rootGenerated','rootExposed','withS','withST']);
 if(result.expected!==119295472)throw Error('grammar count');
 result.maxTrace=Math.max(...rows.map(x=>x.stats.maxTrace));
 result.maxProduct=Math.max(...rows.map(x=>x.stats.maxProduct));
 result.largeTests=rows.reduce((a,x)=>a+x.stats.largeTests,0);
 return result;
}
if(require.main===module){
 if(process.argv.includes('--lower'))console.log(JSON.stringify(lower()));
 else console.log(JSON.stringify(upper()));
}
module.exports={lower,upper};
