'use strict';
function source(m,row,i){
 const id=String(i).padStart(4,'0'),q=row.proof,pack=w=>[...w].reduce((n,c,j)=>n+(BigInt(c)<<BigInt(3*j)),0n);
 const xy='['+m.xy.map(([a,b])=>'('+a+','+b+')').join(',')+']';
 return `import PhysicalObserverDiameterCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos132.ObserverDiameter.Cases
open Erdos132.ObserverPatterns (Model)
open Erdos132.ObserverDiameter

def d${id} : Model := ⟨${pack(m.word)},${xy}⟩
def w${id} : Witness := ⟨(${q.t.join(',')}),${q.spoke},(${q.target.join(',')}),${q.old}⟩
theorem d${id}_bounded : checked d${id} w${id}=true := by decide
end Erdos132.ObserverDiameter.Cases
#print axioms Erdos132.ObserverDiameter.Cases.d${id}_bounded
`;
}
module.exports=source;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 const cases=read('seven-physical-observer-inputs.json'),rows=read('seven-observer-diameter-witnesses.json'),
   check=require('./verify-seven-observer-diameter-witnesses.js'),shard=Number(process.argv[2]),dir=process.argv[3],count=Number(process.argv[4]||4);
 if(cases.length!==757||rows.length!==757||!dir||!Number.isInteger(shard)||shard<0||shard>=count)throw Error('missing witness');
 fs.mkdirSync(dir,{recursive:true});const manifest=[];
 cases.forEach((m,i)=>{if(i%count!==shard)return;
   const q=check(m);if(JSON.stringify(q)!==JSON.stringify(rows[i]))throw Error('different radius witness');
   fs.writeFileSync(path.join(dir,'PhysicalObserverDiameter'+String(i).padStart(4,'0')+'.lean'),source(m,q,i));
   manifest.push({i,...q});});
 fs.writeFileSync(path.join(dir,'trace-manifest.json'),JSON.stringify(manifest)+'\n');console.log(JSON.stringify(manifest));
}
