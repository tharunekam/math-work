'use strict';
const {genericMovingBank}=require('./generic-moving-bank.js');
function genericFiveGrade(model,s=37,p=65521){
 const bank=genericMovingBank(model,s,p),{R,pts,old,stats}=bank,{mulE,subE,term,add,sub,mul,eq,O}=R;
 // The origin can be included separately regardless of its final spoke.
 if(bank.chargeCenter)pts.push([0,0]);
 const budget=8-old.length;
 const metric=(a,b)=>mulE(subE(a[0],b[0]),subE(a[1],b[1])),base=new Set(old),init=[0,1,2,3,4],extras=[],fresh=new Map();
 for(let i=5;i<pts.length;i++){const a=new Set();for(const j of init){const d=metric(pts[i],pts[j]);if(!base.has(d))a.add(d);}if(a.size<=budget){extras.push(i);fresh.set(i,[...a]);}}
 const cache=new Map();function edge(i,j){const k=Math.max(i,j)*pts.length+Math.min(i,j);if(!cache.has(k))cache.set(k,metric(pts[i],pts[j]));return cache.get(k);}
 const small=extras.filter(i=>fresh.get(i).length<budget),palettes=new Set(extras.filter(i=>fresh.get(i).length===budget).map(i=>fresh.get(i).sort((a,b)=>a-b).join(',')));let max=5,nodes=0;
 function visit(chosen,pool,used,fixed){max=Math.max(max,5+chosen.length);nodes++;
  for(let k=0;k<pool.length;k++){if(5+chosen.length+pool.length-k<=max)break;const i=pool[k],p=new Set(used);for(const h of fresh.get(i))p.add(h);for(const j of chosen){const h=edge(i,j);if(!base.has(h))p.add(h);}
   if(p.size>budget||fixed&&[...p].some(h=>!fixed.has(h)))continue;
   visit([...chosen,i],pool.slice(k+1),p,fixed);
  }
 }
 visit([],small,new Set(),null);
 for(const t of palettes){const q=new Set(t.split(',').map(Number)),cand=extras.filter(i=>fresh.get(i).every(h=>q.has(h)));if(cand.length+5>max)visit([],cand,new Set(),q);}
 if(old.length===4)return {h:model.h,P:model.P,at:s,prime:p,stats,positions:pts.length,eligible:extras.length,small:small.length,palettes:palettes.size,nodes,calibratedMaximum:max};
 const pins=model.P.map(([a,j])=>[term(a,j),term(-a,-j)]),seen=[],axes=[];
 for(let i=0;i<5;i++)for(let j=0;j<i;j++){
  const t=mul(pins[i][0],pins[j][0]);if(seen.some(v=>eq(v,t)))continue;seen.push(t);
  const levels=[];for(const [x,y] of pins){const b=add(x,mul(t,y));if(!levels.some(l=>eq(l,b)))levels.push(b);}
  if(levels.length!==3)continue;
  const symmetric=levels.every(a=>levels.some(b=>!add(a,b).size));
  axes.push({levels,multiplicity:symmetric?2:1});
 }
 const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 function similar(a,b){return perms.some(([i,j,k])=>eq(mul(sub(a[1],a[0]),sub(b[k],b[i])),mul(sub(a[2],a[0]),sub(b[j],b[i]))));}
 let extraBound=0;const matches=axes.map(a=>axes.map(b=>similar(a.levels,b.levels)));
 for(let mask=1;mask<1<<axes.length;mask++){const I=axes.map((_,i)=>i).filter(i=>mask>>i&1);if(I.every(i=>I.every(j=>matches[i][j])))extraBound=Math.max(extraBound,I.reduce((a,i)=>a+axes[i].multiplicity,0));}
 return {h:model.h,P:model.P,at:s,prime:p,stats,positions:pts.length,eligible:extras.length,small:small.length,palettes:palettes.size,nodes,calibratedMaximum:max,weakAxisMultiplicity:axes.map(a=>a.multiplicity),weakAxisAffineMatches:matches,uncalibratedBound:extraBound,maximum:max+extraBound};
}
module.exports={genericFiveGrade};
if(require.main===module)console.log(JSON.stringify(genericFiveGrade(require('./cover-5.json').terminal[Number(process.argv[2])],Number(process.argv[3]||37))));
