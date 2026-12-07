"use strict";
const assert=require('node:assert/strict'),cp=require('node:child_process'),path=require('node:path');
const {runtime}=require('./cell-runtime'),{runShell}=require('./portable-graph'),cutsDir=__dirname,n=51;
function verify(L,options={}){
 assert([50,54,56,58,60,62,64].includes(L));const mode=L===56?'threshold':'newthreshold';
 const cuts=JSON.parse(cp.execFileSync(process.execPath,[path.join(cutsDir,'replay.js'),mode,String(L)],{maxBuffer:3000000}));
 assert.deepEqual(cuts,require('./'+mode+'-'+L+'.json'));
 const U=require('./prefix-inputs.json'),raw=require('./assignment-and-scalars.json'),Q=runtime({sources:U.sources,data:{}}),FF=Q.get('fixed-law52'),groups=Q.get('transposition-panels').groups(n);
 const keys=[12,10,4,13,11,14],seeds=require('./reference-centers.json').initial;
 const anchors=keys.map(k=>FF.anchor52(U,runtime,seeds[k],groups)),counts=keys.map(()=>0);let least=Infinity;
 function bound(f){for(let j=0;j<anchors.length;j++){const q=FF.evaluate52(anchors[j],f,L);if(q&&q.strict){counts[j]++;least=Math.min(least,q.lower);return q.lower;}}return null;}
 const pp=require('./compact-planes.json'),refs={natural:U.natural,gram:require('./primitive-gram.json'),log:Q.get('tangent').logBounds,rows:pp.rows.map(r=>({...r,lg:pp.logs}))};
 const axes=require('./direction-panels.json')[Math.max(56,L)].directions,rules=L<56?[]:require('./interval-rules.json');
 const res=runShell(L,raw,cuts,refs,axes,rules,runtime,bound,options);
 const row={...res,anchorKeys:keys,anchorCounts:counts,least};
 assert.deepEqual(row,require('./independent-graphs.json').find(x=>x.L===L));return row;
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]))));
