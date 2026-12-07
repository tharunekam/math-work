'use strict';
function step(model,n,L,words,pending,count) {
 if(!Number.isSafeInteger(count)||count<1)throw Error('invalid batch count');
 const moves=words.map(f=>f.flatMap((v,i)=>v===i?[]:[[i,v]])),lhs=256n*BigInt(n*n),rhs=BigInt(L)*1000000000n,rows=[];let live=pending.slice();const score=(p,a)=>a.reduce((s,[i,j])=>s+p.cost[i][j],p.base);
 function safe(p){const mx=Math.max(...p.cost.map(row=>Math.max(...row.map(Math.abs))));if(!p.cost.every(row=>row.every(Number.isSafeInteger))||!Number.isSafeInteger(p.base)||!Number.isSafeInteger(Math.abs(p.base)+n*mx))throw Error('unsafe sums');}
 while(live.length&&rows.length<count){const first=live[0];let p=null,which=0;for(;which<model.partitionCount;which++){const v=model.plane(words[first],which);safe(v);if(lhs*BigInt(score(v,moves[first]))>rhs&&lhs*v.lower(words[first])>BigInt(L)*v.scale){p=v;break;}}
  if(!p)return {n,L,rows,pending:live,firstUnresolved:first,complete:false};
  const rest=[];let lo=null,worst=null;for(const i of live){const v=score(p,moves[i]);if(lhs*BigInt(v)<=rhs){rest.push(i);continue;}if(lo===null||v<lo){lo=v;worst=i;}}
  if(lo===null||lhs*p.lower(words[worst])<=BigInt(L)*p.scale)throw Error('bad worst certificate');
  rows.push([first,which,live.length-rest.length,String(lo)]);live=rest;
 }return {n,L,rows,pending:live,firstUnresolved:null,complete:live.length===0};
}module.exports={step};