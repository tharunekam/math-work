'use strict';
const fs=require('node:fs'),path=require('node:path'),model=require('./seven-rigid-box-extensions.js');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const rows=read('seven-observer-first-charts.json'),cases=read('seven-physical-observer-inputs.json'),bank=read('seven-observer-spoke-words.json');
if(rows.length!==757||cases.length!==757||bank.length!==757)throw Error('incomplete observer case bank');
let stars=0,nodes=0,offCap=0;
for(const [i,p] of cases.entries()){
  const first=[],c={xy:p.xy,hues:p.word};
  const capped=model(c,10n**22n,{firstChartOnly:true,onFirstChart:r=>first.push(r)});
  const open=model(c,10n**22n,{firstChartOnly:true,cap:66});
  first.sort((a,b)=>a.word.localeCompare(b.word));
  const record={i,first,nodes:capped.nodes,offCap:open.cappedFormalLeaves};
  if(capped.cappedFormalLeaves || JSON.stringify(record)!==JSON.stringify(rows[i]) ||
      JSON.stringify(first.map(r=>r.word))!==JSON.stringify(bank[i].words))throw Error('first-chart mismatch at '+i);
  stars+=first.length;nodes+=capped.nodes;offCap+=open.cappedFormalLeaves;
}
console.log(JSON.stringify({models:cases.length,stars,nodes,capped:0,offCap}));
