'use strict';
const assert=require('node:assert/strict');
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
const D=range(3),code=[0,1,2,2,3,0],cross=(i,j)=>6+3*i+j;
const coordinates=[...D.map(i=>[3,4,5,i,...D.map(j=>cross(i,j))]),...D.map(j=>[0,1,2,3+j,...D.map(i=>cross(i,j))])];
function operation(lines,n){
  const op=range(n).map(()=>new Int8Array(n).fill(-1));
  for(const l of lines)for(const x of l)for(const y of l)if(x!==y){
    const p=l.find(v=>v!==x&&v!==y);assert.ok(op[x][y]===-1||op[x][y]===p);op[x][y]=p;
  }return op;
}
function markedFrames(m){
  const buckets=range(5).map(()=>[]);
  for(const o of m.roots){
    // Reorder the canonical ordered line, external point, its products and private points.
    const order=[1,2,3,0,4,5,6,7,8,9,10,11,12];
    const lines=o.lines.map(l=>l.map(x=>order.indexOf(x))),op=operation(lines,13);
    const marked=D.find(k=>{const [i,j]=D.filter(x=>x!==k);return op[4+i][4+j]===k;});
    const k=op[4][5]===6?4:marked===undefined?0:marked+1;
    buckets[k].push({lines,op});
  }return buckets;
}
const frames=models.map(markedFrames);
const sitePairs=[[[0,5],[1,4]],[[2,5],[1,6]]];
function commutes(frame,pairs){
  const [[i,j],[k,l]]=pairs;return frame.op[i][j]===frame.op[k][l];
}
const localCounts=sitePairs.map(pair=>range(5).map(k=>frames.map(m=>m[k].filter(f=>commutes(f,pair)).length)));
assert.deepEqual(localCounts,[0,1].map(()=>[[8,32],[0,0],[0,0],[0,0],[0,0]]));
const indices=code.map((s,i)=>!s?frames[0][0].findIndex(f=>commutes(f,sitePairs[i===0?0:1])):0);
const lines=code.flatMap((kind,i)=>{
  const where=[...coordinates[i],...range(6).map(j=>15+6*i+j)];
  return frames[0][kind][indices[i]].lines.map(l=>l.map(x=>where[x]));
});
const op=operation(lines,51);
function hull(seed){
  const a=[...seed];for(let j=1;j<a.length;j++)for(let i=0;i<j;i++){
    const x=op[a[i]][a[j]];if(x!==-1&&!a.includes(x))a.push(x);
  }return a.sort((x,y)=>x-y);
}
const h1=hull([1,4,6]),h2=hull([2,3,7]),common=h1.filter(x=>h2.includes(x)),whole=hull([...new Set([...h1,...h2])]);
assert.deepEqual(h1,[1,4,6,10,12,14,15,47]);
assert.deepEqual(h2,[2,3,7,10,11,12,15,47]);
assert.deepEqual(common,[10,12,15,47]);assert.equal(whole.length,51);
console.log(JSON.stringify({signature:code,numberOfSignaturesByRelabeling:18,localTypedMarkCounts:frames.map(b=>b.map(x=>x.length)),
  localCommutationCountsBySymbolAndModel:localCounts,oneAllCyclicLocalFillingIndices:indices,
  seeds:[[1,4,6],[2,3,7]],generatedHulls:[h1,h2],fourCommonPoints:common,hullOfTheirUnionSize:whole.length,
  allCyclicFillingsExcluded:18*8**6,unrestrictedTypedLocalFillingsExcluded:18*40**6},null,2));
