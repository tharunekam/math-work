// Exact finite check of graph triples and quadruples, conditional on saturated common-host charts.
import assert from 'node:assert/strict';
const mod=x=>(x%3+3)%3;
const vectors=n=>Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**(n-j-1))%3));
const P=vectors(3).filter(v=>v.find(x=>x!==0)===1);
const M=vectors(6);
const val=(m,p)=>[mod(m[0]*p[0]+m[1]*p[1]+m[2]*p[2]),mod(m[3]*p[0]+m[4]*p[1]+m[5]*p[2])];
const values=M.map(m=>P.map(p=>val(m,p)));
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const off=(a,b)=>a.every((x,i)=>x!==b[i]);
const kernel=(i,j)=>{const k=P.map((_,k)=>k).filter(k=>eq(values[i][k],values[j][k]));return k.length===1?k[0]:-1;};
const fixed=M.findIndex(m=>eq(m,[1,0,0,0,1,0]));
function valid(a){
 const edges=[];
 for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
  const u=a[i],v=a[j],p=kernel(u,v);
  if(p<0)return null;
  if(a.some(w=>w!==u&&w!==v&&!off(values[w][p],values[u][p])))return null;
  edges.push(p);
 }
 return edges;
}
const det=(a,b,c)=>mod(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]));
const candidates=[];let collinear=0,quadruples=0,tested=0;
for(let j=0;j<M.length;j++)if(j!==0&&j!==fixed){
 const e=valid([0,fixed,j]);if(!e)continue;
 candidates.push(j);
 if(new Set(e).size===3&&det(...e.map(k=>P[k]))===0)collinear++;
}
for(let i=0;i<candidates.length;i++)for(let j=i+1;j<candidates.length;j++){
 tested++;if(valid([0,fixed,candidates[i],candidates[j]]))quadruples++;
}
const result={projectivePoints:P.length,maps:M.length,fixed,thirdMapsTested:M.length-2,compatibleThirdMaps:candidates.length,collinearTriples:collinear,quadruplesTested:tested,compatibleQuadruples:quadruples,thirdMapIndices:candidates};
assert.equal(P.length,13);assert.equal(M.length,729);assert.equal(candidates.length,36);assert.equal(collinear,36);assert.equal(tested,630);assert.equal(quadruples,0);
console.log(JSON.stringify(result,null,2));
