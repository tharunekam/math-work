"use strict";

const fs = require("node:fs");
const {evenLifts} = require("./even-lifts");
const {signRows,product} = require("./frozen-raw-search");
const {prepareAffine} = require("./prepared-affine-stage");

function experiment(seed, request) {
  const {held,target=132,budget=20000,shard=0,parts=1,outside=53}=request;
  if(!Number.isInteger(held)||held<66||held>=target||target>200||
     !Number.isInteger(parts)||parts<1||!Number.isInteger(shard)||shard<0||shard>=parts||
     !Number.isSafeInteger(budget)||budget<1)throw Error("invalid request");
  const prefix=(words,n)=>words.map((w,k)=>w.slice(0,Math.floor(n/(k+1)))).join("/");
  const omit=prefix(seed,outside);
  // Pool by the entire short affine cofactor signature. No array or cut
  // depending on early raw signs is shared between different signatures.
  const groups=new Map(), positives=[], capped=[];
  let leaves=0,skipped=0,selected=0,closed=0,visits=0;
  const enumeration=evenLifts(seed,held,words=>{
    const index=leaves++;
    if(prefix(words,outside)===omit){++skipped;return;}
    if(index%parts!==shard)return;
    const key=prefix(words,target-held-1);
    if(!groups.has(key))groups.set(key,[]);
    groups.get(key).push({index,words});
    ++selected;
  });
  for(const group of groups.values()) {
    const solve=prepareAffine(group[0].words,held,target);
    for(const {index,words} of group){
      const q=solve(words,budget);
      visits+=q.visited;
      if(q.rows){
        const c=product(signRows(q.rows,target),target);
        if(c.some(x=>Math.abs(x)>1))throw Error("invalid output signs");
        positives.push({index,rows:q.rows});
        break;
      } else if(q.complete)++closed;
      else capped.push(index);
    }
    if(positives.length)break;
  }
  return {request,enumeration,skipped,selected,groups:groups.size,closed,visits,capped,positives};
}
module.exports={experiment};
if(require.main===module){
  const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
  const request=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
  console.log(JSON.stringify(experiment(seed,request)));
}
