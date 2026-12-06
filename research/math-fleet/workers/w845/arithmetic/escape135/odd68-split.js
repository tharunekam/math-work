"use strict";
const {prepareEscape}=require("./prepared-escape");
function split(heads,indices,seed,{B,N,end,budget}){
 const groups=new Map();
 for(const i of indices){
  const key=heads[i].words.map((w,j)=>w.slice(0,Math.floor(22/(j+1)))).join("/");
  if(!groups.has(key))groups.set(key,[]);
  groups.get(key).push(i);
 }
 let visits=0;const result=[],open=[],witnesses=[];
 for(const entries of groups.values()){
  const solve=prepareEscape(heads[entries[0]].words,B,N,seed,{earlyCut:75,middleCut:91,minimumMiddleDistance:3});
  for(const i of entries){
   const children=[];
   const z=solve(heads[i].words,budget,end,b=>children.push(b));
   visits+=z.visited;
   if(z.rows)witnesses.push({i,rows:z.rows});
   else if(!z.complete)open.push(i);
   else result.push({i,children});
  }
 }
 return {visits,result,open,witnesses};
}
module.exports={split};
