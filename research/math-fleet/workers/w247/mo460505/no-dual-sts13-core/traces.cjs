'use strict';

function candidateTraces(models,core) {
  function key(degrees) {
    const counts=Array(7).fill(0);
    for(const value of degrees) counts[value]++;
    return counts.join(',');
  }
  const targets=new Set;
  for(const model of models)for(let set=0;set<(1<<13);set++) {
    const degree=Array(13).fill(0);
    for(const line of model)if(line.every(i=>(set>>i)&1))
      for(const i of line)degree[i]++;
    targets.add(key(degree.filter((_,i)=>(set>>i)&1)));
  }
  const remaining=Array.from({length:27},()=>new Uint8Array(13));
  for(let i=25;i>=0;i--){
    remaining[i].set(remaining[i+1]);
    for(const x of core[i])remaining[i][x]++;
  }
  const degree=new Uint8Array(13),chosen=[],accepted=[];
  function extend(i,mask){
    if(chosen.length>13)return;
    for(let x=0;x<13;x++)if(degree[x]===2&&!remaining[i][x])return;
    if(i===26){
      const signature=key(chosen.map(j=>core[j].filter(v=>degree[v]===3).length));
      if(targets.has(signature))accepted.push(mask);
      return;
    }
    if(i>0)extend(i+1,mask);
    if(core[i].some(x=>degree[x]===3))return;
    for(const x of core[i])degree[x]++;
    chosen.push(i);extend(i+1,mask|(1<<i));chosen.pop();
    for(const x of core[i])degree[x]--;
  }
  extend(0,0);
  return accepted;
}

function geometry(models,which) {
  const core=models[which], masks=candidateTraces(models,core);
  const stars=core[0].slice().sort((a,b)=>a-b).map(x=>core.flatMap((t,i)=>i&&t.includes(x)?[i]:[]));
  const pairs=[], edge=[];
  for(let j=1;j<26;j++) for(let i=1;i<j;i++) pairs.push([i,j]);
  for(let j=0;j<5;j++) for(let i=0;i<j;i++) edge.push([i,j]);
  const factors=[],deg=[0,0,0,0,0],chosen=[];
  function factorsAt(i) {
    if(i===10) { if(deg.every(x=>x===2)) factors.push(chosen.slice());return; }
    const [a,b]=edge[i],cap=2-Math.max(deg[a],deg[b]);
    for(let k=0;k<=cap;k++) {
      deg[a]+=k;deg[b]+=k;chosen.push(k);factorsAt(i+1);
      chosen.pop();deg[a]-=k;deg[b]-=k;
    }
  }
  factorsAt(0);
  const cols=masks.map(mask=>{
    const restrictions=stars.map(star=>{
      const t=star.flatMap((x,i)=>mask>>x&1?[i]:[]);
      if(t.length===0)return -1;
      if(t.length!==2)throw Error('bad star size');
      return edge.findIndex(([a,b])=>a===t[0]&&b===t[1]);
    });
    return {mask,restrictions,coordinates:pairs.flatMap(([a,b],i)=>(mask>>a&1)&&(mask>>b&1)?[i]:[])};
  });
  const pairLocal=pairs.map(([a,b])=>{
    const s=stars.findIndex(t=>t.includes(a)&&t.includes(b));
    if(s<0)return null;
    const i=stars[s].indexOf(a),j=stars[s].indexOf(b);
    return [s,edge.findIndex(([x,y])=>x===i&&y===j)];
  });
  return {stars,pairs,edge,factors,cols,pairLocal};
}

module.exports={geometry};
