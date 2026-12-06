"use strict";
const {enumerate}=require("./original-order");
const packet=require("./four-free-results.json");
const rows=[];
for(const input of packet.results){
  const limit=input.best+1;
  const checked=enumerate(input.free,limit,Infinity,false);
  if(checked.capped||checked.best!==input.best)throw Error("maximum for "+input.free);
  for(let degree=9;degree<=limit;degree++){
    if(checked.counts[degree]!==input.counts_from_degree_9[degree-9])throw Error("count at "+input.free+" / "+degree);
  }
  rows.push({free:input.free,nodes:checked.visits,best:checked.best});
}
rows.sort((a,b)=>a.nodes-b.nodes);
const visits=rows.reduce((sum,row)=>sum+row.nodes,0);
if(rows.length!==126||visits!==74739518)throw Error("replay totals");
console.log(JSON.stringify({panels:rows.length,visits,rows},null,2));
