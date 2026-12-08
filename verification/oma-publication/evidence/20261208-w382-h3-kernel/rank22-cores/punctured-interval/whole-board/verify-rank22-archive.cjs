"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const {decodeTree}=require("../packed-tree.cjs");
const {verifyOmissionTree}=require("../verify-omissions.cjs");
const {fastEnumerateHalf}=require("../../enumerate-free-halves.cjs");
const identity=Array.from({length:46},(_,i)=>i);
const source=path.join(__dirname,"rank22");
const recorded=JSON.parse(fs.readFileSync(path.join(source,"full-receipt.json"),"utf8"));
const out=process.argv[2];
fs.mkdirSync(out,{recursive:true});
const all={words:0,nodes:0,physical_progressions:0,physical_sites:0};
const used=new Set(),wholeDigest=crypto.createHash("sha256");
for(const part of recorded.partitions) {
  const root=path.join(source,"part-"+part.part),summary=JSON.parse(fs.readFileSync(path.join(root,"receipt.json"),"utf8"));
  const keys=Object.keys(all),sums=Object.fromEntries(keys.map(k=>[k,0])),words=new Set(),pg=[];
  const prefixes=new Set(summary.traversals.map(t=>t.prefix));
  for(const p of prefixes){if(used.has(p))throw Error("overlapping prefix: "+p);used.add(p);}
  for(let i=0;i<summary.pages;i++){
    const filename="page-"+i+".jsonl",bytes=fs.readFileSync(path.join(root,filename));
    pg.push({file:filename,bytes:bytes.length,sha256:crypto.createHash("sha256").update(bytes).digest("hex")});
    wholeDigest.update(bytes);
    for(const line of bytes.toString("ascii").trim().split("\n")){
      const [w,payload]=JSON.parse(line);
      if(words.has(w)||!prefixes.has(w%256))throw Error("duplicate or incorrect prefix for "+w);
      words.add(w);
      const v=verifyOmissionTree(w,18,{a:0,n:0,cap:0},decodeTree(payload),identity);
      sums.words++;
      for(const k of ["nodes","physical_progressions","physical_sites"])sums[k]+=v[k];
    }
  }
  for(const p of prefixes)fastEnumerateHalf(45,22,identity,w=>{
      if(!words.delete(w))throw Error("missing admissible rank-22 word: "+w);
    },{prefixWidth:8,prefixBits:p});
  if(words.size||keys.some(k=>sums[k]!==summary[k]))throw Error("independent rank22 partition mismatch");
  for(const k of keys)all[k]+=sums[k];
  fs.writeFileSync(path.join(out,"part-"+part.part+".json"),JSON.stringify({part:part.part,verified:sums,pages:pg})+"\n");
  console.log(JSON.stringify({part:part.part,verified:sums}));
}
if(used.size!==256||Object.keys(all).some(k=>all[k]!==recorded.verified[k]))throw Error("incomplete physical audit");
const report={verified:all,groups:recorded.partitions.length,prefixes:used.size,stream_sha256:wholeDigest.digest("hex"),
  input_archive:recorded.evidence_commit,canonical_condition:"rank22 gives opposite <=18"};
fs.writeFileSync(path.join(out,"complete.json"),JSON.stringify(report,null,2)+"\n");
console.log(JSON.stringify(report));