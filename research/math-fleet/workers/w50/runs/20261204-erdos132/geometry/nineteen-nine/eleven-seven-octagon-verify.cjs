'use strict';
const gram=require('./complete-metric-gram.cjs'),{makeGrade}=require('./branch-endpoints.cjs'),{boards}=require('./fixed-circle-palettes.cjs'),{runCircle}=require('./fixed-circle-observers.cjs'),{test}=require('./cubic-observer-extension.cjs');
const {joint}=require('./joint-cubic-observers.cjs');
function check(word,depth=100000){
 const n=8,z=gram.setup(n,word),v=gram.initialVerdict(z);if(v)return {rule:v};
 const edges=[],rank=z.pair;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rank[i][j]===7)edges.push([i,j]);
 const q=makeGrade(8,7)({m:n,w:edges,seed:[...word].map(c=>1<<(c-1))});if(!q.ok)return {rule:q.rule};
 const sets=q.circles.map(t=>Array.from({length:n},(_,i)=>i).filter(i=>(t>>i)&1)).sort((a,b)=>b.length-a.length);
 for(const pins of sets){const c=boards(pins,rank);if(c.free.length)continue;const r=c.fixed.map(code=>[code,runCircle(8,rank,pins,code)]);if(r.every(([,rows])=>rows.every(x=>!x.unknown&&x.max<3)))return {rule:'circle-observers',pins,rows:r};}
 const obs=test(n,word,depth);if(obs.open)return {rule:'open',...obs};if(obs.candidates.length<3)return {rule:'cubic-observers',...obs};const together=joint(word,obs.candidates);return {rule:together.hits.length?'open':'joint-cubic-observers',...obs,together};
}
module.exports={check};
if(require.main===module){const fs=require('node:fs'),r=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify({i:r.i,results:r.words.map(w=>[w,check(w)])}));}