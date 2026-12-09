'use strict';
const {E6,matrix,resolver}=require('./seven-core-transversal-index.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
function exchangeEight(records,patterns,small){const R=resolver(small),all=[0,1,2,3,4,5,6],known=new Map();let raw=0,eligible=0;
 for(const id of records){const A=matrix(patterns[id],7);for(const a of all){const S=all.filter(k=>k!==a),ext=R.extensions(E6.map(([i,j])=>A[S[i]][S[j]]));
  for(const V of ext){if(!V.some((v,j)=>v!==A[a][S[j]]))continue;raw++;
   const E=Array.from({length:8},()=>Array(8).fill(-1));for(const i of all)for(const j of all)E[i][j]=A[i][j];S.forEach((k,j)=>E[k][7]=E[7][k]=V[j]);E[a][7]=E[7][a]=6;
   const word=[];for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)word.push(E[i][j]);if(new Set(word).size!==7)continue;
   let ok=true;for(const d of S){const P=[...all,7].filter(k=>k!==d),old=E6.map(([i,j])=>E[P[i]][P[j]]),v=P.slice(0,6).map(i=>E[i][P[6]]);if(new Set([...old,...v]).size<=6&&!R.accepts(old,v)){ok=false;break;}}
   if(!ok)continue;eligible++;const k=canonicalMetric(word,8);if(!known.has(k))known.set(k,{word:k,original:word.join(''),template:id,omitted:a});
  }
 }}return {raw,eligible,words:[...known.values()]};}
module.exports={exchangeEight};
