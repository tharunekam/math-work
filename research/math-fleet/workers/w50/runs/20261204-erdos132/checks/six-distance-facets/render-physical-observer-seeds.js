'use strict';
function renderSeed(model,i){
  const s=String(i).padStart(4,'0');
  const word=[...model.word].reduce((n,c,j)=>n+(BigInt(c)<<BigInt(3*j)),0n);
  const coords='['+model.xy.map(([x,y])=>'('+x+','+y+')').join(',')+']';
  return `import PhysicalObserverSeedCore

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.ObserverPatterns.Cases
open Erdos132.ObserverPatterns

def m${s} : Model := ⟨${word},${coords}⟩

theorem m${s}_charts : seedCharts m${s}=true := by decide
end Erdos132.ObserverPatterns.Cases
#print axioms Erdos132.ObserverPatterns.Cases.m${s}_charts
`;
}
module.exports=renderSeed;
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const cases=read('seven-physical-observer-inputs.json'),checks=read('physical-observer-seed-receipt.json'),seed=require('./verify-physical-observer-seeds.js');
  const shard=Number(process.argv[2]),out=process.argv[3],count=Number(process.argv[4]||16);
  if(!out||!Number.isInteger(shard)||shard<0||shard>=count||cases.length!==757)throw Error('bad shard');
  fs.mkdirSync(out,{recursive:true});const manifest=[];
  cases.forEach((m,i)=>{if(i%count!==shard)return;const r=seed(m);if(JSON.stringify(r)!==JSON.stringify(checks[i]))throw Error('bad interval chart');
    const name='PhysicalObserverSeed'+String(i).padStart(4,'0'),src=renderSeed(m,i);fs.writeFileSync(path.join(out,name+'.lean'),src);manifest.push({...r,i,bytes:Buffer.byteLength(src)});});
  fs.writeFileSync(path.join(out,'trace-manifest.json'),JSON.stringify(manifest)+'\n');console.log(JSON.stringify(manifest));
}
