'use strict';
const assert=require('node:assert/strict');
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
const bin2=v=>v*(v-1)/2;
function inspect(m){
  const out={};
  for(const a of range(13)){
    const rays=m.lines.filter(l=>l.includes(a)).map(l=>l.filter(v=>v!==a));
    const signed=range(6).map(()=>Array(6).fill(0));
    for(const [i,j] of choose(range(6),2)){
      const [p,q]=rays[i],[r,s]=rays[j];
      if(m.op[p][s]===m.op[q][r])signed[i][j]=signed[j][i]=1;
      if(m.op[p][r]===m.op[q][s]){assert.equal(signed[i][j],0);signed[i][j]=signed[j][i]=-1;}
    }
    for(let v=0;v<729;v++){
      const signs=range(6).map(i=>[0,1,-1][Math.floor(v/3**i)%3]);
      const vertices=range(6).filter(i=>signs[i]);
      const parent=range(6);const find=x=>parent[x]===x?x:find(parent[x]);
      let edges=0;
      for(const [i,j] of choose(vertices,2))if(signed[i][j]*signs[i]*signs[j]<0){
        const x=find(i),y=find(j);assert.ok(x!==y);parent[x]=y;edges++;
      }
      const k=vertices.length;
      assert.ok(3*(bin2(k)-edges)>=2*bin2(k)-k);
      out[k]=Math.max(out[k]||0,edges);
    }
  }return out;
}
const local=models.map(inspect);
function minSquares(sum,count){
  const q=Math.floor(sum/count),r=sum-q*count;return (count-r)*q*q+r*(q+1)**2;
}
const N=1463,M=2926;
const floor=range(N+1).map(n=>{
  const d=26*M-20*n,ss=minSquares(d,M);
  return ss-13*d-2*(39*(N-n)+10*n);
});
assert.equal(Math.min(...floor),111188);
const d=26*66,paritySquares=33*(25**2+27**2);
const cyclicW=(paritySquares-d)/2-143*9;
const cyclicOpen=(2*cyclicW-12*d)/3;
const anySix=Math.ceil((1009470+2*111188)/3);
const cyclicSix=Math.ceil((cyclicW+2*(cyclicOpen+99/3))/3);
assert.deepEqual([cyclicW,cyclicOpen,anySix,cyclicSix],[20196,6600,410616,11154]);
console.log(JSON.stringify({maxNegativeEdgesOnSignedSubsetBySize:local,globalMixturesChecked:N+1,
  globalOpenWedgeFloor:Math.min(...floor),allCyclicRootWedgeFloor:cyclicW,
  allCyclicUnconditionalSixPairFloor:Math.ceil(cyclicW/6),allCyclicRootOpenWedgeFloor:cyclicOpen,
  globalSixPairFloorAssumingNoSeven:anySix,allCyclicRootOpenWedgeFloorAssumingNoSeven:cyclicOpen+99/3,
  allCyclicRootSixPairFloorAssumingNoSeven:cyclicSix},null,2));
