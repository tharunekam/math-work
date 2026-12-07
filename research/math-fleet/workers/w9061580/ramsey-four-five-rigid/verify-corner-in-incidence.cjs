'use strict';
const base=require('./verify-minimum-deficit.cjs');
const indexed=require('./verify-indexed-edge.cjs');
const matching=require('./verify-matched-edges.cjs');
const corners=require('./verify-marked-corner.cjs');
function admissiblePhysicalCorner(rows,A,B) {
  const u=A.findIndex(m=>base.count(m)===1);
  const z=base.vertices(A[u])[0];
  const neighborhood=1|(A[z]<<1)|(rows[z]<<11);
  const graph=Array(24).fill(0);
  graph[0]=2046;
  for(let a=0;a<10;a++)graph[a+1]=1|(A[a]<<1)|(rows[a]<<11);
  for(let b=0;b<13;b++){
    graph[b+11]=B[b]<<11;
    for(let a=0;a<10;a++)graph[b+11]|=((rows[a]>>b)&1)<<(a+1);
  }
  const g=base.subgraph(graph,neighborhood);
  if(g.length!==10||g.reduce((s,m)=>s+base.count(m),0)!==30)return false;
  if(g.some(m=>base.vertices(m).some(i=>g[i]&m)))return false;
  for(let mask=0;mask<1024;mask++){
    if(base.count(mask)===5&&base.vertices(mask).every(i=>!(g[i]&mask)))return false;
  }
  return true;
}
function compare(A,B,D,tables) {
  const index=corners.cornerIndex(A),output=[];
  for(const projected of [false,true]){
    let group=[];
    for(let j=0;j<3;j++){
      let matchingPhysicalLeaves=0;
      const options={...D,cornerIndex:projected?index:null,observeTerminal:(rows,a,b)=>{
        if(admissiblePhysicalCorner(rows,a,b))matchingPhysicalLeaves++;
      }};
      const result=indexed.fastOne(A,B,options,tables[j],44,1843,null,[0,8,10][j]);
      group.push([result.search.nodes,result.search.physicalLeaves,matchingPhysicalLeaves,result.search.solutions]);
    }
    output.push(group);
  }
  for(let j=0;j<3;j++){
    if(output[0][j][2]!==output[1][j][1]||output[1][j][1]!==output[1][j][2])throw Error('Physical leaf mismatch in group '+j);
  }
  return output;
}
if(require.main===module){
  const [A,B]=base.inputs(),D=base.catalogData(A,B),tables=matching.matchingIndices(A,B,D,44);
  const output=compare(A,B,D,tables);
  if(JSON.stringify(output)!==JSON.stringify([[[4471,14,2,0],[4803,18,0,0],[768,12,0,0]],[[2412,2,2,0],[3544,0,0,0],[531,0,0,0]]]))throw Error('Recorded comparison differs');
  console.log(JSON.stringify(output));
}
module.exports={compare};
