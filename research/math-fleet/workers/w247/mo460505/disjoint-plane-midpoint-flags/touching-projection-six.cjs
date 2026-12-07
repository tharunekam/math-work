'use strict';
const assert=require('node:assert/strict');
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
const {all,mappings}=require('./shared-line-perspectivities.cjs');
const bin2=n=>n*(n-1)/2;
function balanced(total,bins) {
  const q=Math.floor(total/bins), r=total%bins;
  return (bins-r)*bin2(q)+r*bin2(q+1);
}
function hostProfile(model) {
  const profile={};
  for(const z of range(13)) {
    const rays=model.lines.filter(l=>l.includes(z));
    const ray=x=>rays.findIndex(l=>l.includes(x));
    const marks=[];
    for(const [a,b] of choose(model.lines.filter(l=>!l.includes(z)),2)) {
      const p=a.find(x=>b.includes(x));
      if(p===undefined)continue;
      const switched=a.filter(x=>x!==p).map(ray);
      if(switched.every(e=>b.some(x=>ray(x)===e)))marks.push(switched);
    }
    const counts=rays.map((_,e)=>marks.filter(m=>m.includes(e)).length);
    const w=counts.reduce((sum,n)=>sum+bin2(n),0);
    const label=[marks.length,w].join(',');
    profile[label]=(profile[label]||0)+1;
    assert.ok(w<=2*marks.length-3);
  }
  return Object.fromEntries(Object.entries(profile).sort());
}
const profiles=models.map(hostProfile);
assert.deepEqual(profiles,[{'6,9':13},{'3,1':3,'3,3':1,'4,2':6,'4,4':3}]);
function wedges(op,S,L) {
  return S.reduce((w,x)=>w+bin2(S.filter(y=>y!==x&&L.includes(op[x][y])).length),0);
}
const subsetCaps=models.map(model=>[3,4,5,6].map(k=>{
  let max=0;
  for(const L of model.lines)for(const S of choose(range(13).filter(x=>!L.includes(x)),k)){
    max=Math.max(max,wedges(model.op,S,L));
  }
  return max;
}));
assert.deepEqual(subsetCaps,[[3,5,7,10],[3,5,7,10]]);
const cyclicFive={};
for(let i=0;i<all[0].length;i++)for(let j=0;j<=i;j++){
  const A=all[0][i],B=all[0][j];
  for(const f of mappings(A,B,5).zeroMaps){
    const S=range(13).filter(x=>x>=3&&f[x]>=0);
    const w=wedges(A.op,S,[0,1,2]);cyclicFive[w]=(cyclicFive[w]||0)+1;
  }
}
assert.deepEqual(cyclicFive,{1:12,3:54,6:84});
const localMinimum=Math.min(...range(430).map(i=>{
  const t=429+i;return balanced(2*t,66)-2*t+429;
}));
const cyclicW=balanced(2*858,66)-143*9;
const sums=range(1464).map(n=>{
  const W=balanced(2*(78*1463-30*n),8778)-117*(1463-n)-30*n;
  return {W,flagFloor:Math.ceil((W-240*n)/10)};
});
assert.ok(sums.every((v,i)=>!i||v.flagFloor<=sums[i-1].flagFloor));
assert.deepEqual([localMinimum,cyclicW,sums[0].W,sums[1463].W],[4719,20163,2681679,1009470]);
const result={rootedProfiles:profiles,tenPointCubicSubsetWedgeMaximaForSizes3to6:subsetCaps,
  mitreFreeCyclicFiveMatchWedgeHistogram:cyclicFive,
  allMixturesChecked:sums.length,rootWedgeFloor:localMinimum,globalWedgeFloorsAtCyclicAndNoncyclic:[sums[0].W,sums[1463].W],
  arbitraryRootSixDirectionFlags:Math.ceil(localMinimum/30),arbitraryGlobalSixDirectionFlags:sums[1463].flagFloor,
  allCyclicRootWedgeFloor:cyclicW,allCyclicRootSixDirectionFlags:Math.ceil(cyclicW/6)};
assert.deepEqual([result.arbitraryRootSixDirectionFlags,result.arbitraryGlobalSixDirectionFlags,result.allCyclicRootSixDirectionFlags],[158,65835,3361]);
console.log(JSON.stringify(result,null,2));
