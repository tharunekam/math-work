
const fs=require('node:fs'),assert=require('node:assert/strict');
const {edgeHistograms,balancedSignatures,makeRowSieve,incomingSignatures,alternateSearch}=require('./solver.js');
const expected=JSON.parse(fs.readFileSync(__dirname+'/receipt.json','utf8'));
const data=[];
for(const [i,hist] of edgeHistograms().entries()){
 const viable=makeRowSieve(hist),accepted=[];const r=balancedSignatures(hist,s=>{if(viable(s))accepted.push(s);});
 const result=accepted.map(p=>alternateSearch(p));assert(result.every(x=>!x.possible));
 data.push({hist,balanced:r.balanced,balancedNodes:r.nodes,local:accepted.length,searchNodes:result.reduce((s,x)=>s+x.nodes,0)});
}assert.deepEqual(data,expected);console.log(JSON.stringify(data));
