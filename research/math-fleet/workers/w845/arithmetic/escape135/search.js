"use strict";

const fs=require("node:fs");
const {prepareEscape}=require("./prepared-escape");
const bounds=[68,75,81,87,93];
const target=136;

function decode(rows,start,end,bits) {
  if(!Number.isSafeInteger(bits)||bits<0)throw Error("invalid child code");
  const result=rows.slice();
  let used=0;
  for(let n=start+1;n<=end;n++) {
    for(let k=1;k<=9;k++) {
      if(n%k!==0)continue;
      result[k-1]+=Math.floor(bits/2**used)%2?"-":"+";
      used++;
    }
  }
  if(bits>=2**used)throw Error("unused bits in child code");
  return result;
}

function search(seed,request) {
  const {level,ids,parts=1,shard=0,budget=3500,split=false}=request;
  if(!Number.isInteger(level)||level<0||level>=bounds.length||split&&level+1>=bounds.length ||
     !Number.isSafeInteger(budget)||budget<1||!Array.isArray(ids)||!Number.isInteger(parts)||parts<1||
     !Number.isInteger(shard)||shard<0||shard>=parts)throw Error("invalid search request");
  const root=seed.map((w,i)=>w.slice(0,Math.floor(bounds[0]/(i+1))));
  let solver=null, visits=0,closed=0;
  const unresolved=[],children=[],witnesses=[];
  for(const [i,id] of ids.entries()){
    if(i%parts!==shard)continue;
    if(!Array.isArray(id)||id.length!==level)throw Error("identifier length mismatch");
    let words=root;
    for(let j=0;j<level;j++)words=decode(words,bounds[j],bounds[j+1],id[j]);
    if(!solver)solver=prepareEscape(words,bounds[level],target,seed,request.constraints??{});
    const generated=[];
    const result=split ? solver(words,budget,bounds[level+1],mask=>generated.push([...id,mask])) :
      solver(words,budget);
    visits+=result.visited;
    if(result.rows)witnesses.push({id,rows:result.rows});
    else if(!result.complete)unresolved.push(id);
    else if(generated.length)children.push(...generated);
    else closed++;
  }
  return {closed,visits,unresolved,children,witnesses};
}
module.exports={search,decode};
if(require.main===module){
  const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
  const request=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
  process.stdout.write(JSON.stringify(search(seed,request))+"\n");
}
