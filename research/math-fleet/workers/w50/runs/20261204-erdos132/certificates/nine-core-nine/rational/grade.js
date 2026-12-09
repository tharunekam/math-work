'use strict';
const fs=require('fs'),path=require('path');
const {rationalChart,triangular}=require('../../ten-core-nine/rational/recover-charts.js');
const {classify}=require('../../twelve-core-extensions/quadratic-observers.js');
function recover(patterns,records){
 const rows=[];
 for(let i=0;i<records.length;i++)for(let j=0;j<(records[i].solutions||[]).length;j++){
  const s=records[i].solutions[j];
  if(s.f!==null||s.lengths.some(x=>String(x).startsWith('-')))continue;
  const c={pattern:i,solution:j,...rationalChart(patterns[i],s)};
  rows.push(c.metric===3?triangular(c):{...c,form:[1,0,c.metric]});
 }
 return rows;
}
if(process.argv[2]==='recover'){
 const patterns=JSON.parse(fs.readFileSync(process.argv[3],'utf8')).patterns;
 const records=JSON.parse(fs.readFileSync(process.argv[4],'utf8')).by_pattern;
 const r=recover(patterns,records);if(r.length!==499)throw Error('input records');console.log(JSON.stringify(r));
}else{
 const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'cores.json'),'utf8'));
 const chunk=Number(process.argv[2]||0);
 const r=rows.slice(100*chunk,100*(chunk+1)).map(c=>({pattern:c.pattern,solution:c.solution,...classify(c,9)}));console.log(JSON.stringify(r));
}
