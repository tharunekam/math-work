"use strict";
const fs=require("node:fs");
const path=require("node:path");
const {decodeTree}=require("../packed-tree.cjs");
const {verifyOmissionTree}=require("../verify-omissions.cjs");
const {fastEnumerateHalf}=require("../../enumerate-free-halves.cjs");
const root=path.join(__dirname,"..","all-rank23");
const recorded=JSON.parse(fs.readFileSync(path.join(root,"receipt.json"),"utf8"));
const identity=Array.from({length:46},(_,i)=>i),seen=new Set();
const total={words:0,nodes:0,physical_progressions:0,physical_sites:0};
for(let p=0;p<recorded.packed_pages;p++){
  const body=fs.readFileSync(path.join(root,"page-"+p+".jsonl"),"utf8");
  for(const line of body.trim().split("\n")){
    const [word,b64]=JSON.parse(line);
    if(seen.has(word))throw Error("duplicated left word "+word);
    seen.add(word);
    const r=verifyOmissionTree(word,17,{a:0,n:0,cap:0},decodeTree(b64),identity);
    total.words++;for(const key of ["nodes","physical_progressions","physical_sites"])total[key]+=r[key];
  }
}
const left=fastEnumerateHalf(45,23,identity,word=>{
  if(!seen.delete(word))throw Error("unproved left mask "+word);
});
if(seen.size||left.count!==2892||Object.entries(total).some(([k,v])=>v!==recorded.physical[k]))
  throw Error("right receipts or complete left enumeration mismatch");
console.log(JSON.stringify({left,check:total,right_interval_cap:false,left_tautological_cap:true}));