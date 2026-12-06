"use strict";
const fs=require("node:fs");
const {signRows,product}=require("./frozen-raw-search");
const {factorOutput}=require("./all-nine-fixed-output");
const {exactBridge}=require("./exact-output-affine");
const {passes}=require("./affine-preflight");

function inventory(seed,request,onPassing=null) {
  const {parts=16,shard=0,budget=200000}=request;
  const target=product(signRows(seed,41),41),c30=target.slice(0,31);
  const ids=[],capped30=[],count9=[];
  let count20=0,count30=0,pre30=0,visits30=0;
  factorOutput(seed,{horizon:9},(prefix,index)=>{
    if(index%parts!==shard)return;
    const r=factorOutput(seed,{horizon:20,hold:9,stem:prefix},(words,rank,changed)=>{
      ++count20;
      if(passes(words,20,c30)){
        ++pre30;
        const v=exactBridge(words,20,c30,30,budget,null);
        count30+=v.leaves;visits30+=v.visits;
        if(!v.complete)capped30.push([index,rank,v.leaves]);
      }
      if(passes(words,20,target)){
        ids.push([index,rank,changed]);
        if(onPassing)onPassing(words,index,rank,changed);
      }
    });
    count9.push([index,r.layers[20]]);
  });
  return {request,count20,pre30,count30,visits30,capped30,passing41:ids,count9};
}
module.exports={inventory};
if(require.main===module){
 const seed=JSON.parse(fs.readFileSync(process.argv[2],"utf8")).rows;
 console.log(JSON.stringify(inventory(seed,JSON.parse(fs.readFileSync(process.argv[3],"utf8")))));
}
