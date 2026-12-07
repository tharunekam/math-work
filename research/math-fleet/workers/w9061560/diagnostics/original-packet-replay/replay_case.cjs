"use strict";
const fs=require("node:fs");
const crypto=require("node:crypto");
const checks=require("./replay_original_packets.cjs");
const expected={
  a61d19d6e183b2cb7f3edfce18b7bf60e80e2e4b:"H1",
  "5c3a50dde27f299b33d47486f472affe1c3ed9ed":"H2",
  "3fad193facd5772089fb5b3c594311c0370a845c":"H3",
  "6314d39c4b26f5d8978b5654046f06e3876430f0":"H4"
};
const file=process.argv[2];
if(!file)throw Error("Pass an original one-file Green case proof");
const raw=fs.readFileSync(file),lean=raw.toString("utf8");
const git=crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
const tag=expected[git];if(!tag)throw Error("Unrecognized source blob "+git);
const {roots,packets}=checks.witnessPackets(lean),{prove}=checks.core(lean);
if(process.argv.includes("--geometry"))checks.run(lean,0,0,true);
const ledger=[];
const stats=()=>({states:0,rounds:0,splits:Array(6).fill(0),clashes:Array(7).fill(0)});
const all=stats(),chunk=tag==="H2"?10:25;
for(let i=0;i<packets.length;i+=chunk){
  const row={from:i,to:Math.min(i+chunk,packets.length),...stats()};
  for(let j=i;j<row.to;j++){
    for(const [red,blue] of packets[j].states){
      if(!prove(red,blue,row))throw Error("Unclosed original seed at packet "+j);
      row.states++;
    }
  }
  all.states+=row.states;all.rounds+=row.rounds;
  row.splits.forEach((x,j)=>all.splits[j]+=x);row.clashes.forEach((x,j)=>all.clashes[j]+=x);
  ledger.push(row);
}
const sum=xs=>xs.reduce((a,b)=>a+b,0);
const name="proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1."+tag+".lean";
const record={input:{filename:name,git_blob:git,sha256:crypto.createHash("sha256").update(raw).digest("hex"),bytes:raw.length},roots:roots.length,packets:packets.length,...all,total_branch_nodes:sum(all.splits),computed_closed_states:sum(all.clashes),ledger};
if(record.states+record.total_branch_nodes!==record.computed_closed_states)throw Error("Incomplete proof forest");
console.log(JSON.stringify(record,null,2));
