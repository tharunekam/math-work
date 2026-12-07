'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {makeContext,totals,proveWord}=require('./opposite.cjs');
const {independentTails}=require('./independent.cjs');
const {enumerateMode}=require('./enumerate.cjs');
const {independentClassifier}=require('./independent-half.cjs');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'capacity-22.json'),'utf8'));
const ctx=makeContext(),physical=independentTails(ctx),independent=independentClassifier();
const proof=totals(),wordsByEven=[];let classifierNodes=0;
for(const [even,count] of [[9,1],[10,3],[11,6],[12,4],[13,1],[14,1]]){
  let words=0,next=0;
  for(let i=0;i<count;i++){
    const primary=[],secondary=[];
    const e=enumerateMode(even,22-even,i,count,w=>{primary.push(w);proveWord(w,19,ctx,proof,physical.check);});
    const c=independent(even,22-even,i,count,w=>secondary.push(w));
    assert.equal(e.first,next);assert.equal(e.first,c.first);assert.equal(e.stop,c.stop);
    next=e.stop;if(i+1===count)assert.equal(next,e.allFixedRows);
    primary.sort((a,b)=>a-b);secondary.sort((a,b)=>a-b);assert.deepEqual(primary,secondary);
    for(let j=1;j<primary.length;j++)assert.notEqual(primary[j-1],primary[j]);
    words+=primary.length;classifierNodes+=c.nodes;
  }
  wordsByEven.push(words);
}
const report={words:proof.words,classifierNodes,nearMasks:proof.nearMasks,legalNearMasks:proof.legal,
  residualStates:proof.active,wordsWithResidual:proof.wordsWithResidual,proofNodes:proof.proofNodes,
  maximumDepth:proof.maxDepth,maximumNodes:proof.maxNodes,physicalBoards:physical.result.physicalBoards,
  positiveBoards:physical.result.positiveBoards,preliminaryCapacity:proof.upperBounds,wordsByEven};
assert.deepEqual(report,expected);console.log(JSON.stringify(report,null,2));
