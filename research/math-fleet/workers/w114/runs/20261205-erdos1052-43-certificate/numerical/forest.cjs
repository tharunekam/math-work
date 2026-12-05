"use strict";

// Run from any directory. The output belongs to exactly one writer.
const fs = require("node:fs");
const path = require("node:path");
const {search, check} = process.env.W114_SOLVER === "high47" ? require("./high47.cjs") : require("./witness.cjs");
const starts = {
  47: {level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},
  61: {level:45,b:61,c:2,D:"33554432",X:[13,19,43,61]}
};
function key(s) { return JSON.stringify([s.level,s.b,s.c,s.D,s.X]); }
function reachable(start, records) {
  const todo=[start], seen=new Set([key(start)]), missing=[];
  for(let i=0;i<todo.length;++i){
    const st=todo[i], w=records.get(key(st));
    if(!w){missing.push(st);continue;}
    for(const child of w.children){
      const k=key(child);
      if(!seen.has(k)){seen.add(k);todo.push(child);}
    }
  }
  return {seen,missing};
}
function produce(start,records,write,seconds,maxZ) {
  const graph=reachable(start,records),startTime=Date.now();
  const todo=graph.missing, known=graph.seen;
  let generated=0,failed=0,i=0;
  while(i<todo.length && Date.now()-startTime<seconds*1000) {
    const state=todo[i++],k=key(state);
    if(records.has(k))continue;
    const witness=search(state,maxZ);
    if(!witness){++failed;continue;}
    if(!check(state,witness))throw Error("Generated invalid witness at "+k);
    write({state,witness});
    records.set(k,witness);
    ++generated;
    for(const child of witness.children){
      const next=key(child);
      if(!known.has(next)){known.add(next);todo.push(child);}
    }
  }
  return {generated,failed,elapsed_seconds:(Date.now()-startTime)/1000};
}
function main(args) {
  const [mode,label,file,secondsText,maxZText]=args;
  if(!["run","verify"].includes(mode)||!starts[label]||!file)throw Error(
    "Usage: node forest.cjs {run|verify} {47|61} output.jsonl [seconds] [maxZ]");
  const records=new Map(),start=starts[label];
  if(fs.existsSync(file)){
    const content=fs.readFileSync(file,"utf8");
    if(content && !content.endsWith("\n"))throw Error("Incomplete last JSONL row in "+file);
    for(const line of content.split("\n")){
      if(!line)continue;
      const {state,witness}=JSON.parse(line), k=key(state);
      if(records.has(k))throw Error("Duplicate row "+k);
      if(!check(state,witness))throw Error("Invalid stored witness "+k);
      records.set(k,witness);
    }
  }else if(mode==="verify")throw Error("Missing certificate file "+file);
  let work={};
  if(mode==="run"){
    const seconds=Number(secondsText??600),maxZ=Number(maxZText??2**45);
    if(!Number.isFinite(seconds)||seconds<=0||!Number.isSafeInteger(maxZ)||maxZ<2)throw Error("Invalid budget");
    fs.mkdirSync(path.dirname(file),{recursive:true});
    const fd=fs.openSync(file,"a");
    try{work=produce(start,records,row=>fs.writeSync(fd,JSON.stringify(row)+"\n"),seconds,maxZ);}
    finally{fs.fsyncSync(fd);fs.closeSync(fd);}
  }
  const graph=reachable(start,records), reachableRows=graph.seen.size-graph.missing.length;
  const report={mode,subroot:Number(label),verified_records:records.size,reachable_records:reachableRows,
    missing:graph.missing.length,complete:graph.missing.length===0,...work,
    first_missing:graph.missing.slice(0,4)};
  console.log(JSON.stringify(report));
  if(mode==="run"&&!report.complete)process.exitCode=2;
}
try{main(process.argv.slice(2));}catch(e){console.error(e.stack);process.exitCode=1;}
