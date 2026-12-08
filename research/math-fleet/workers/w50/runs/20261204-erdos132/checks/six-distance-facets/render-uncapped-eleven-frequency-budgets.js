'use strict';
const fs=require('node:fs'),path=require('node:path');
function generate(records,width=60){
 const counts=[...new Set(records.map(r=>r[3].join(',')))].sort(),out=[];
 for(let k=0;k<counts.length;k+=width){
  const lines=['import UncappedFrequencyBudget','set_option maxHeartbeats 0','namespace Erdos132.UncappedFrequencyBudget.Rows'];
  for(let i=k;i<Math.min(k+width,counts.length);i++){const xs=counts[i].split(',').map(Number),r=55-xs.reduce((a,b)=>a+b,0);
   lines.push('def f'+i+' (j : Fin 5) : Nat := ['+xs.join(',')+'][j.val]?.getD 0','theorem profile'+i+' : exhausted f'+i+' '+r+'=true := by decide','#print axioms Erdos132.UncappedFrequencyBudget.Rows.profile'+i);
  }
  lines.push('end Erdos132.UncappedFrequencyBudget.Rows','');out.push(['UncappedFrequencyRow'+String(k).padStart(3,'0'),lines.join('\n')]);
 }return out;
}
module.exports=generate;
if(require.main===module){
 const bank=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-anchor-word-banks.json'),'utf8')),check=require('./check-eleven-sparse-seven-four-hue.js');
 const records=check(bank,true).proof.frequencyCases;
 if(records.length!==12749)throw Error('Unexpected census');
 for(const [name,s]of generate(records))fs.writeFileSync(path.join(process.argv[2],name+'.lean'),s);
}
