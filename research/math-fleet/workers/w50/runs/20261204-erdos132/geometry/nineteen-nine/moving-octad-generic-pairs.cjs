'use strict';
const {matrix,E6,resolver}=require('./seven-core-transversal-index.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const {octadFilter}=require('./ten-singleton-octad-filter.cjs');
function joinGeneric(result,small,octadWords){
 const A=matrix(Array.from(result.word,Number),8),validOctad=octadFilter(octadWords),R=resolver(small),out=new Set(),profiles=result.generic.map(x=>Array.from(x,Number)),P=Array.from({length:8},(_,j)=>j);
 function choose(k,prefix=[],start=0){if(prefix.length===k)return [prefix];let rs=[];for(let j=start;j<8;j++)rs.push(...choose(k,[...prefix,j],j+1));return rs;}
 let inspected=0;for(let i=0;i<profiles.length;i++)for(let j=i+1;j<profiles.length;j++)for(let hue=0;hue<7;hue++){
  const u=profiles[i],v=profiles[j],G=A.map((r,h)=>[...r,u[h],v[h]]);G.push([...u,-1,hue],[...v,hue,-1]);const word=[];for(let a=0;a<10;a++)for(let b=a+1;b<10;b++)word.push(G[a][b]);inspected++;
  // The two individual radial profiles have already passed their six- and seven-subset tests.
  let ok=true;for(const old of choose(6)){const t=[...old,8,9],tags=new Set();for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)tags.add(G[t[a]][t[b]]);if(tags.size!==7){ok=false;break;}}
  if(!ok||!validOctad(word))continue;for(const old of choose(5)){const t=[...old,8,9],base=E6.map(([a,b])=>G[t[a]][t[b]]),last=t.slice(0,6).map(a=>G[a][9]);if(new Set([...base,...last]).size<7&&!R.accepts(base,last)){ok=false;break;}}
  if(ok)out.add(canonicalMetric(word,10));
 }return {inspected,words:[...out]};
}
module.exports={joinGeneric};
