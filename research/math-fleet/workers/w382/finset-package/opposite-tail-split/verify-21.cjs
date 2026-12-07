'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {makeContext}=require('./opposite.cjs');
const {independentTails}=require('./independent.cjs');
const {enumerateMode}=require('./enumerate.cjs');
const {independentClassifier}=require('./independent-half.cjs');
const {speedWord,fastStats}=require('./fast-opposite.cjs');
const witness=791139472704641195504970989n;
assert.equal(witness.toString(2).length,90);
assert.equal([...witness.toString(2)].filter(b=>b==='1').length,40);
let physicalProgressions=0;
for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
  const progression=[0,1,2,3].map(j=>1n<<BigInt(a+j*d)).reduce((x,y)=>x|y,0n);
  assert.notEqual(witness&progression,progression);physicalProgressions++;
}
assert.equal(physicalProgressions,1305);
const layout=[[8,1],[9,16],[10,40],[11,40],[12,24],[13,6],[14,1]];
const ctx=makeContext(),physical=independentTails(ctx),independent=independentClassifier();
const parts=[],modes=[],prefixCounts=Array(4096).fill(0);
for(const [a,count] of layout){
  let nextRow=0;
  for(let i=0;i<count;i++){
    const proof=fastStats(),before=physical.result.physicalBoards,words=[],cliques=[];
    const gen=enumerateMode(a,21-a,i,count,w=>{
      words.push(w);speedWord(w,20,ctx,proof,physical.check);
    });
    const check=independent(a,21-a,i,count,w=>cliques.push(w));
    assert.equal(gen.first,nextRow);assert.equal(gen.first,check.first);assert.equal(gen.stop,check.stop);
    nextRow=gen.stop;if(i+1===count)assert.equal(nextRow,gen.allFixedRows);
    words.sort((x,y)=>x-y);cliques.sort((x,y)=>x-y);
    assert.deepEqual(words,cliques);
    for(let j=0;j<words.length;j++){
      if(j)assert.notEqual(words[j-1],words[j]);prefixCounts[words[j]%4096]++;
    }
    parts.push({enumeration:gen,proof,physicalBoards:physical.result.physicalBoards-before,classifierNodes:check.nodes});
  }
}
assert.equal(physical.result.positiveBoards,0);
function sum(list){
  const s={words:0,nearNodes:0,active:0,wordsWithResidual:0,proofNodes:0,physicalBoards:0,classifierNodes:0,maxDepth:0};
  for(const r of list){
    for(const k of ['words','nearNodes','active','wordsWithResidual','proofNodes'])s[k]+=r.proof[k];
    s.physicalBoards+=r.physicalBoards;s.classifierNodes+=r.classifierNodes;s.maxDepth=Math.max(s.maxDepth,r.proof.maxDepth);
  }
  return s;
}
for(const [a] of layout)modes.push({even:a,odd:21-a,...sum(parts.filter(r=>r.enumeration.even===a))});
const report={total:sum(parts),modes,parts,prefixCounts};
assert.deepEqual(report,JSON.parse(fs.readFileSync(path.join(__dirname,'capacity-21.json'),'utf8')));
console.log(JSON.stringify({total:report.total,modes},null,2));
