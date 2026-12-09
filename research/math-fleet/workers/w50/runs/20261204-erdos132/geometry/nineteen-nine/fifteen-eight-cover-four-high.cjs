'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {decide}=require('./branch-endpoints.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const expected=require('./fifteen-eight-cover-four-high.json');
for(const n of [12,13,14,15]){
 const rows=[],T=nineQuartetTable(gram),graphs=graphOrbits(n,8,n);
 for(let i=0;i<graphs.length;i++){
  const edges=graphs[i];if(!coverAtMost(edges,4)||coverAtMost(edges,3))continue;
  const cheap=makeGrade(n,edges,7,null,8,12);
  let v=decide(n,edges,cheap,1);
  if(v.frontier)v=decide(n,edges,makeGrade(n,edges,7,T,8,12),30000);
  if(v.frontier)throw Error('open '+n+'/'+i);rows.push({i,...v});
 }
 if(JSON.stringify(rows)!==JSON.stringify(expected[n]))throw Error('receipt differs at '+n);
 console.log('PASS',n,rows.length,'orbits',rows.reduce((a,v)=>a+v.nodes,0),'nodes');
}
