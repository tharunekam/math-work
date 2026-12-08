'use strict';
/* Normalize the equilateral base of the conic chart and ask only for its
   exact defining linear palette identities and residual quadratic equation. */
function targetData(F){
 const sites=[...F.triangle,...[0,1,2,3,4,5,6].filter(i=>!F.triangle.includes(i))],W=Array.from({length:7},()=>Array(7).fill(-1));let t=0;
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)W[i][j]=W[j][i]=Number(F.word[t++]);
 const side=W[sites[0]][sites[1]],hues=[side,...[0,1,2,3,4].filter(c=>c!==side)],ids=Object.fromEntries(hues.map((c,i)=>[c,i]));
 if(W[sites[0]][sites[2]]!==side||W[sites[1]][sites[2]]!==side)throw Error('equilateral base not measured');
 let word='';for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)word+=ids[W[sites[i]][sites[j]]];
 const h=c=>ids[c]===0?0:16**(ids[c]-1),[U,V]=F.vars.map(h),terms=[];
 function target(items,tag){const p=new Map();for(const [m,q] of items)p.set(m,(p.get(m)||0)+q);
   const poly=[...p].filter(([,q])=>q!==0).sort((a,b)=>a[0]-b[0]);if(poly.length)terms.push({tag,poly});}
 F.K.forEach(([a,b,c],i)=>target([[h(i),F.H],[U,-a],[V,-b],[0,-c]],'palette-'+i));
 const [A,B,C,D,E,G]=F.R[0];target([[2*U,A],[U+V,B],[2*V,C],[U,D],[V,E],[0,G]],'conic');
 if(terms.length!==3)throw Error('expected two nontrivial palette identities and the conic equation');
 return {idx:F.idx,sourceWord:F.word,sitePermutation:sites,huePermutation:hues,word,H:F.H,free:F.vars,palette:F.K,quad:F.R[0],base:F.base,terms};}
module.exports=targetData;
