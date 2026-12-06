"use strict";
const {certify}=require("../replay");
const shards=require("./shards.json");
function run(){
  const corrections=require("./repairs.json"),curves={};
  function include(file){
    for(const [n,chain] of Object.entries(require("./"+file))){
      if(Object.hasOwn(curves,n))throw Error("duplicate certificate "+n);
      curves[n]=chain;
    }
  }
  for(const shard of shards.shards)for(const file of shard.files)include(file);
  for(const file of corrections.files)include(file);
  if(Object.keys(curves).length!==shards.checked+shards.pending.length)throw Error("incomplete certificate set");
  for(const row of shards.pending)if(!Object.hasOwn(curves,row.n))throw Error("missing repair "+row.n);
  const result=certify(curves);
  if(result.initialOrder!==700||result.certifiedOrders!==700||result.compositeHits!==0||String(result.complementaryFactors)!=="2,701")throw Error("incomplete enumeration");
  return result;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
