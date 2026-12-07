'use strict';
const {system,twinGroups}=require('./restoration.cjs');
const {prepareCore,coreFilter}=require('./filter.cjs');
const {restoreWeights}=require('./weighted.cjs');
const {physicalResult}=require('./colour.cjs');
function scanDouble(id,word,limit){
 const old=system(13,word),all=Array.from({length:13},(_,j)=>j),twins=twinGroups(old,all),cls=new Int8Array(13);
 twins.forEach((c,k)=>c.forEach(i=>cls[i]=k));const distinct=new Set,outputs=[],unresolved=[];
 const t={physicalFlags:0,retainedFlags:0,profiles:0,tightIntervals:0,nodes:0,colourNodes:0,found:0,limited:0};
 let pos=0;for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++,pos++)if(word[pos]==='1'){
  const missing=[a,b,c],E=word.substring(0,pos)+'0'+word.substring(pos+1);
  for(const x of missing){const [y,z]=missing.filter(i=>i!==x);t.physicalFlags++;
    const key=cls[x]+','+[cls[y],cls[z]].sort((a,b)=>a-b).join(',');
    if(distinct.has(key))continue;distinct.add(key);t.retainedFlags++;
    if(old.degree[x]<40||all.some(k=>k!==y&&k!==z&&old.degree[k]<39)||old.codeg[y][z]>7)continue;
    const Z=prepareCore(E,[y,z]),ij=[Z.g.index[1<<y|1<<z],Z.g.index[1<<y|1<<x],Z.g.index[1<<z|1<<x]];
    const res=coreFilter(Z,(e,L,H,need)=>{
      if(ij.some(i=>H[i]!==2))return;const lo=L.slice();for(const i of ij)lo[i]=2;t.tightIntervals++;
      const s=restoreWeights(Z,e,lo,H,need,limit);t.nodes+=s.nodes;t.colourNodes+=s.colourNodes;
      if(s.limited){unresolved.push([pos,x,[...e]]);t.limited++;}
      if(s.answer){outputs.push([pos,x,[...e],physicalResult(Z,[y,z],s.answer).word]);t.found++;}
    });t.profiles+=res.profiles;
  }
 }
 return{id,t,outputs,unresolved};
}
module.exports={scanDouble};
