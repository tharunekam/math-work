'use strict';
const {prepare,searchSides}=require('./fifteen-eight-side-grade.cjs');
const {graphOrbits}=require('./diameter-blocks.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const G=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
function verify(n,i,limit){
 const Q=nineQuartetTable(G.gram),angle=angleTest(n,7,true),edges=graphOrbits(n,8,n)[i];
 const cache=new Map(),gram=G.testPrincipal(()=>false),words=[];
 function final(d){const rule=gram(n,d,cache,G.gram)||angle(d)||G.mixed(n,d,cache,()=>null,G.gram);
  if(!rule)words.push(d.map(v=>32-Math.clz32(v)).join(''));return rule;
 }const result=searchSides(n,edges,prepare(n,edges,Q),limit,final);return {i,...result,words};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(...process.argv.slice(2).map(Number))));
