'use strict';
const {inputs,variance}=require('./verify-minimum-deficit.cjs');
const {cornerIndex}=require('./verify-marked-corner.cjs');

// Direct physical graphs on fixed ordered roles v,u,I,J0,J1,H0,...,H4.
function checkOneByTwo(A) {
  const full=cornerIndex(A,true).byRole,high=cornerIndex(A.filter(g=>variance(g)>=6),true).byRole;
  function scoped(index) {return new Map([...index].filter(([k])=>k.startsWith('1,2:')).map(([k,v])=>[Number(k.slice(4)),new Set(v)]))}
  const all=new Map(scoped(full)),hi=new Map(scoped(high)),nbr=Array(10).fill(0),deg=Array(10).fill(0);
  function toggle(i,j,d){nbr[i]^=1<<j;nbr[j]^=1<<i;deg[i]+=d;deg[j]+=d}
  for(const [a,b]of [[0,1],[0,2],[1,3],[1,4]])toggle(a,b,1);
  const edges=[];
  for(let i=5;i<10;i++)for(let j=5;j<i;j++)edges.push([i,j]);
  for(let i=2;i<=4;i++)for(let j=5;j<10;j++)edges.push([i,j]);
  edges.push([2,3],[2,4]);
  const pop=Array(1024).fill(0);for(let i=1;i<1024;i++)pop[i]=pop[i>>1]+(i&1);
  function ind(mask,need){
    while(pop[mask]>=need){
      const bit=mask&-mask,i=31-Math.clz32(bit);
      mask^=bit;
      if(need===1||ind(mask&~nbr[i],need-1))return true;
    }
    return false;
  }
  function consume(index,key,pattern){
    const options=index.get(key);
    if(!options||!options.delete(pattern))throw Error('Physical graph missing '+key+':'+pattern);
    if(!options.size)index.delete(key);
  }
  let visited=0,accepted=0,eligible=0;
  function search(pos,need,key,pattern){
    if(!need){
      visited++;
      if(ind(1023,5))return;
      consume(all,key,pattern);accepted++;
      const f=deg.reduce((s,x)=>s+(x-3)**2,0);
      if(f>=6){consume(hi,key,pattern);eligible++}
      return;
    }
    for(let e=pos;e<=edges.length-need;e++){
      const [i,j]=edges[e];if(deg[i]===4||deg[j]===4||(nbr[i]&nbr[j]))continue;
      toggle(i,j,1);
      search(e+1,need-1,e<25?key|(1<<e):key,e>=25?pattern|1<<(e-25):pattern);
      toggle(i,j,-1);
    }
  }
  search(0,11,0,0);
  if(all.size||hi.size||accepted!==30030||eligible!==11400)throw Error('Incomplete corner comparison');
  return {physicallyPossibleAfterDegreeAndTriangleBound:visited,accepted,highVariance:eligible};
}
if(require.main===module)console.log(JSON.stringify(checkOneByTwo(inputs()[0])));
module.exports={checkOneByTwo};