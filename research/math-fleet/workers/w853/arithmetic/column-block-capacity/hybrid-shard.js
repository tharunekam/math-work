"use strict";
const fs=require("node:fs"),zlib=require("node:zlib"),crypto=require("node:crypto");
const {generate}=require("./build-shard");
const {verifyShard}=require("./verify-prefix-shard");
const table=require("../../research-notes/asymptotic/reflection-scale-panel.json");
const [mode,file,n,...ds]=process.argv.slice(2);
if(mode==="generate"){
  const prefix=ds.map(Number);
  const {packet}=generate(Number(n),prefix[0],prefix,table);
  fs.writeFileSync(file,zlib.gzipSync(Buffer.from(JSON.stringify(packet)+"\n"),{level:9}));
}else if(mode==="replay"){
  const raw=zlib.gunzipSync(fs.readFileSync(file)),p=JSON.parse(raw),result=verifyShard(p);
  if(p.analyticEnergy!=="reflection-scale-panel"||result.open!=="0")throw Error("incomplete analytic shard");
  console.log(JSON.stringify({prefix:p.fixedPrefix||[p.first],receipt:result,sourceSHA256:crypto.createHash("sha256").update(raw).digest("hex"),energyCuts:p.cuts.filter(v=>v.energy).length,exactFallbacks:p.cuts.filter(v=>v.certifiedLower||v.compactLower||v.exact).length,originalRootVerdict:null}));
}else throw Error("use generate FILE ORDER PREFIX... or replay FILE");
