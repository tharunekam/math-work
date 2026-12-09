'use strict';
const fs=require('node:fs');
const {engine}=require('./primary-fast-shell.cjs');
const plan=require('./primary-thirteen-angular-tail-plan.json');
const part=Number(process.argv[2]||0),parts=Number(process.argv[3]||16),limit=Number(process.argv[4]||400000),output=process.argv[5]||'primary-thirteen-exhaustive.json';
if(!Number.isInteger(part)||!Number.isInteger(parts)||parts<1||part<0||part>=parts||!Number.isSafeInteger(limit)||limit<1)throw Error('Invalid shard or node budget');
const graph=engine(13,11,true,false,true,true,false,true),ids=plan.frontierAtStart.map(r=>r[0]),rows=[];
for(let j=part;j<ids.length;j+=parts){const row=graph.one(ids[j],limit);rows.push(row);console.log(JSON.stringify(row));fs.writeFileSync(output,JSON.stringify(rows));}
console.log(JSON.stringify({count:rows.length,nodes:rows.reduce((s,r)=>s+r.nodes,0),frontier:rows.reduce((s,r)=>s+r.frontier,0)}));if(rows.some(r=>r.frontier))process.exitCode=1;