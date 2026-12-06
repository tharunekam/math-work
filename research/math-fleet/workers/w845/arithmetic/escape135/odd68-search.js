"use strict";
const {prepareEscape}=require("./prepared-escape");
function run(heads,seed,{parts,shard,budget,indices=null}){
 const chosen=(indices??heads.map((_,i)=>i)).filter(i=>i%parts===shard);
 const sig=w=>w.map((s,i)=>s.slice(0,Math.floor(22/(i+1)))).join("/");
 const groups=new Map();for(const i of chosen){const key=sig(heads[i].words);if(!groups.has(key))groups.set(key,[]);groups.get(key).push(i);}
 const open=[],witnesses=[];let closed=0,visits=0;
 for(const idx of groups.values()){
  const solve=prepareEscape(heads[idx[0]].words,68,136,seed,{earlyCut:75,middleCut:91,minimumMiddleDistance:3});
  for(const i of idx){const a=solve(heads[i].words,budget);visits+=a.visited;
   if(a.rows)witnesses.push({i,id:heads[i].id,rows:a.rows});
   else if(!a.complete)open.push(i);else closed++;}
 }
 return {parts,shard,budget,tested:chosen.length,closed,open,witnesses,visits};
}
module.exports={run};