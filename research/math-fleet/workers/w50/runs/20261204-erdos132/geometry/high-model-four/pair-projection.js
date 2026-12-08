'use strict';
// A pair of off-circle positions requires their two radial equations to have the same v.
function modelFourPairProjection(rows,K,P,res,F){
 const wild=rows.filter(z=>z.polys===null),eq=wild.map(t=>P.prepare(K.build(t.i,t.j,t.k).r)),edges=[],generic=wild.map(()=>[]);
 const diagonal=t=>t.i===t.j&&t.j===t.k;
 for(let i=0;i<wild.length;i++)for(let j=0;j<i;j++){
  if(diagonal(wild[i])&&diagonal(wild[j])){edges.push([j,i,[]]);continue;}
  const a=eq[i],b=eq[j],det=a.p.length===1||b.p.length===1?[1n]:res(a.p,b.p);
  const support=det.length?P.uniq([a.special,b.special,P.sf(det)]).map(x=>x.join(',')):null;
  edges.push([j,i,support]);if(support===null){generic[i].push(j);generic[j].push(i);}
 }
 function max(p,k=0){let n=k;for(let i=0;i<p.length&&k+p.length-i>n;i++)n=Math.max(n,max(p.slice(i+1).filter(j=>generic[p[i]].includes(j)),k+1));return n;}
 return {wild:wild.map(t=>[t.i,t.j,t.k]),generic:max(wild.map((_,i)=>i)),edges};
}
module.exports={modelFourPairProjection};
