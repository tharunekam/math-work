"use strict";
const {prepareEscape}=require("./prepared-escape");
const {decode}=require("./search");
function testChildren(heads,table,seed,request){
 const {parts,shard,budget,B=68,split=75,N=136}=request;
 const groups=new Map();
 for(const row of table){if(row.i%parts!==shard)continue;
  const words=heads[row.i].words;
  const key=words.map((w,j)=>w.slice(0,Math.floor(22/(j+1)))).join("/");
  if(!groups.has(key))groups.set(key,[]);
  groups.get(key).push(row);
 }
 const residual=[],witnesses=[];let tested=0,closed=0,visits=0;
 for(const entries of groups.values()){
  let solver=null;
  for(const {i,children} of entries){
   const open=[];
   for(const bits of children){
    const words=decode(heads[i].words,B,split,bits);
    if(!solver)solver=prepareEscape(words,split,N,seed,{earlyCut:75,middleCut:91,minimumMiddleDistance:3});
    const r=solver(words,budget);tested++;visits+=r.visited;
    if(r.rows)witnesses.push({i,bits,rows:r.rows});
    else if(r.complete)closed++;
    else open.push(bits);
   }
   if(open.length)residual.push({i,children:open});
  }
 }
 return {shard,parts,budget,tested,closed,visits,residual,witnesses};
}
module.exports={testChildren};