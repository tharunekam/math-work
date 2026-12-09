'use strict';
const {canonicalMetric}=require('./canonical-small-metric.cjs');
function octadFilter(possible){const allowed=new Set(possible),cache=new Map(),index=Array.from({length:10},()=>[]);let k=0;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)index[i][j]=index[j][i]=k++;
 const ies=[];for(let a=0;a<10;a++)for(let b=a+1;b<10;b++){const S=Array.from({length:10},(_,i)=>i).filter(i=>i!==a&&i!==b),I=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)I.push(index[S[i]][S[j]]);ies.push(I);}
 return word=>{for(const I of ies){const raw=I.map(i=>Number(word[i])),counts=Array(7).fill(0);for(const c of raw)counts[c]++;if(!counts.includes(1))continue;
  const local=Array(7).fill(-1);let q=0;const id=raw.map(v=>local[v]<0?(local[v]=q++):local[v]).join('');
  let ok=cache.get(id);if(ok===undefined){ok=allowed.has(canonicalMetric(raw,8));if(cache.size<600000)cache.set(id,ok);}if(!ok)return false;
 }return true;};
}
module.exports={octadFilter};
