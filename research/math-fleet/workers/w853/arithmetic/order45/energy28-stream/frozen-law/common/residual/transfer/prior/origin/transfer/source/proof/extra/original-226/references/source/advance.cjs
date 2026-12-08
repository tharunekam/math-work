'use strict';
function initial(words){return {next:words.map((_,i)=>i),steps:[],unresolved:false};}
function advance(n,L,G,words,ledger,limit){
 const lhs=256n*BigInt(n)**2n,rhs=BigInt(L)*1000000000n;
 const moves=words.map(f=>f.flatMap((v,i)=>i===v?[]:[[i,v]]));
 const price=(t,i)=>moves[i].reduce((p,[d,k])=>p+BigInt(t.cost[d][k]),BigInt(t.base));
 const steps=ledger.steps.slice();let live=ledger.next.slice(),unresolved=false;
 for(let it=0;it<limit&&live.length;it++){
  const ix=live[0];let matrix,part=0;
  for(;part<4;part++){const t=G.at(words[ix],part);if(price(t,ix)*lhs>rhs){matrix=t;break;}}
  if(!matrix){unresolved=true;break;}
  const remaining=[];let min=null;
  for(const i of live){const value=price(matrix,i);if(value*lhs>rhs){if(min===null||value<min)min=value;}else remaining.push(i);}
  if(min===null)throw Error('nonpositive first support');steps.push([ix,part,live.length-remaining.length,String(min)]);live=remaining;
 }
 return {next:live,steps,unresolved};
}
function terminal(v,n){let m=null;for(const row of v.steps)if(m===null||BigInt(row[3])<BigInt(m))m=row[3];return {covered:!v.next.length,leaves:n,minimum:m,planes:v.steps};}
module.exports={initial,advance,terminal};