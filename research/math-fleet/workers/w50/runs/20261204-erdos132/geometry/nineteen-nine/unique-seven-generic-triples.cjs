'use strict';
const {matrix,E6,resolver}=require('./seven-core-transversal-index.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
function subsets(n,k){const A=[];function rec(t,i){if(t.length===k){A.push(t.slice());return;}for(let j=i;j<n;j++){t.push(j);rec(t,j+1);t.pop();}}rec([],0);return A;}
function joinThree(result,small){
 const profiles=result.generic.map(w=>Array.from(w,Number)),P=matrix(Array.from(result.word,Number),7),R=resolver(small),good=new Set();
 const tests8=subsets(10,8),tests7=subsets(10,7).filter(t=>t[6]>=7);let assignments=0,allOctads=0;
 for(let a=0;a<profiles.length;a++)for(let b=a+1;b<profiles.length;b++)for(let c=b+1;c<profiles.length;c++){
  const rows=[profiles[a],profiles[b],profiles[c]],D=P.map((r,i)=>r.concat(rows.map(s=>s[i])));for(let i=0;i<3;i++)D.push(rows[i].concat([-1,-1,-1]));
  for(let x=0;x<7;x++)for(let y=0;y<7;y++)for(let z=0;z<7;z++){assignments++;D[7][8]=D[8][7]=x;D[7][9]=D[9][7]=y;D[8][9]=D[9][8]=z;
   if(!tests8.every(t=>{const freq=new Uint8Array(7);for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)freq[D[t[i]][t[j]]]++;return freq.every(h=>h>=2);}))continue;allOctads++;
   if(!tests7.every(t=>{const raw=E6.map(([i,j])=>D[t[i]][t[j]]),last=t.slice(0,6).map(i=>D[i][t[6]]);return new Set([...raw,...last]).size===7||R.accepts(raw,last);}))continue;
   const word=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)word.push(D[i][j]);good.add(canonicalMetric(word,10));
  }
 }
 return {assignments,allOctads,words:[...good]};
}
module.exports={joinThree};
