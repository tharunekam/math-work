'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
function census(m){
 const graphs=graphOrbits(m,9,11),hist={},matching={},witnesses=[];
 for(let i=0;i<graphs.length;i++){
  const D=graphs[i];if(coverAtMost(D,3))continue;
  const edge=new Set(D.map(([a,b])=>(1<<a)|(1<<b)));
  const partners=D.map(([a,b])=>D.flatMap(([c,d],j)=>{
   if(a===c||a===d||b===c||b===d)return [];
   return [a,b].some(x=>[c,d].some(y=>edge.has((1<<x)|(1<<y))))?[]:[j];
  }));
  const deg=partners.map(p=>p.length),max=Math.max(...deg),p=deg.indexOf(max);
  hist[max]=(hist[max]||0)+1;
  let largest=0;
  function clique(pool,k){
   largest=Math.max(largest,k);
   for(let j=0;j<pool.length;j++){if(k+pool.length-j<=largest)break;
    clique(pool.slice(j+1).filter(v=>partners[pool[j]].includes(v)),k+1);}
  }
  clique(D.map((_,j)=>j),0);matching[largest]=(matching[largest]||0)+1;
  witnesses.push([i,p,...partners[p].slice(0,2)]);
 }
 return {m,enumerated:graphs.length,selected:witnesses.length,hist,matching,witnesses};
}
module.exports={census};
if(require.main===module)console.log(JSON.stringify(Array.from({length:6},(_,i)=>census(8+i))));
