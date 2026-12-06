"use strict";
const {verifyShard}=require("./verify-prefix-shard");
function verifyOrder(n){
  if(!Number.isInteger(n)||n<4||n>69)throw Error("order");
  const ix=require("./order"+n+"/receipt.json");let copies=0n,strict=0n,identity=0n;
  for(let first=1;first<n;first++){
    const key="./order"+n+"/first-"+first+".json";
    let packet;
    if(ix.storage==="gzip"){
      const bytes=require("node:zlib").gunzipSync(require("node:fs").readFileSync(require("node:path").join(__dirname,key+".gz")));
      const hash=require("node:crypto").createHash("sha256").update(bytes).digest("hex");
      if(hash!==ix.packetSHA256[first-1])throw Error("packet digest "+first);
      packet=JSON.parse(bytes.toString("utf8"));
    }else packet=require(key);
    const value=verifyShard(packet);
    if(value.first!==first||value.n!==n||value.open!=="0"||JSON.stringify(value)!==JSON.stringify(ix.shards[first-1]))throw Error("shard "+first);
    strict+=BigInt(value.strict);identity+=BigInt(value.identity);
  }
  copies=1n;for(let k=2;k<n;k++)copies*=BigInt(k);
  if(identity!==1n||strict+identity!==copies||String(copies)!==ix.checked||String(strict)!==ix.strict||ix.shards.length!==n-1)throw Error("factorial coverage");
  return {n,checked:String(copies),strict:String(strict),identity:String(identity),originalRootVerdict:null};
}
module.exports={verifyOrder};
if(require.main===module)console.log(JSON.stringify(verifyOrder(Number(process.argv[2])),null,2));
