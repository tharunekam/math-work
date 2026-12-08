'use strict';
function renderRow(model,row,i){
  const id=String(i).padStart(4,'0'),pack=w=>[...w].reduce((n,c,j)=>n+(BigInt(c)<<BigInt(3*j)),0n);
  const triple=a=>'('+a.join(',')+')',xy='['+model.xy.map(([x,y])=>'('+x+','+y+')').join(',')+']';
  const entries='['+row.first.map(t=>'⟨'+pack(t.word)+',⟨'+triple(t.indices)+','+triple(t.colors)+','+t.common+'⟩⟩').join(',')+']';
  return `import PhysicalObserverExtensionCore

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.ObserverPatterns.ExtensionCases
open Erdos132.ObserverPatterns

def m${id} : Model := ⟨${pack(model.word)},${xy}⟩
def es${id} : List Entry := ${entries}
theorem m${id}_rows : rowCoverage m${id} (es${id}.map Entry.word)=true := by decide
theorem m${id}_cap : noCappedFive m${id} es${id}=true := by decide
end Erdos132.ObserverPatterns.ExtensionCases
#print axioms Erdos132.ObserverPatterns.ExtensionCases.m${id}_rows
#print axioms Erdos132.ObserverPatterns.ExtensionCases.m${id}_cap
`;
}
module.exports=renderRow;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const cases=read('seven-physical-observer-inputs.json'),rows=read('seven-observer-first-charts.json'),
    words=read('seven-observer-spoke-words.json'),compute=require('./seven-rigid-box-extensions.js');
  const shard=Number(process.argv[2]),out=process.argv[3],count=Number(process.argv[4]||16);
  if(!out||!Number.isInteger(shard)||shard<0||shard>=count||cases.length!==757||rows.length!==757)throw Error('bad case set');
  fs.mkdirSync(out,{recursive:true});const manifest=[];
  cases.forEach((m,i)=>{if(i%count!==shard)return;
    const first=[],c={xy:m.xy,hues:m.word},v=compute(c,10n**22n,{firstChartOnly:true,onFirstChart:x=>first.push(x)});
    first.sort((a,b)=>a.word.localeCompare(b.word));
    if(v.cappedFormalLeaves||v.nodes!==rows[i].nodes||JSON.stringify(first)!==JSON.stringify(rows[i].first)||
       JSON.stringify(first.map(x=>x.word))!==JSON.stringify(words[i].words))throw Error('physical row mismatch at '+i);
    const src=renderRow(m,rows[i],i),name='PhysicalObserverRows'+String(i).padStart(4,'0');
    fs.writeFileSync(path.join(out,name+'.lean'),src);manifest.push({i,family:m.family,idx:m.idx,starRows:first.length,nodes:v.nodes,bytes:Buffer.byteLength(src)});});
  fs.writeFileSync(path.join(out,'trace-manifest.json'),JSON.stringify(manifest)+'\n');console.log(JSON.stringify(manifest));
}
