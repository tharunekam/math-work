// Two compulsory support choices must be jointly extendible to at least
// one row on every other support. A fourth short on a mixed secant excludes
// the proposed third local shape, even if its two individual pair tests pass.
export function compulsorySupportPairs(g,graph,signed,locked=[19,27],pairWidth=5,roundLimit=4) {
 const {rows,byShort}=graph,{rep,add,sub}=g,sets=signed.map(s=>new Set(s)),per=Array.from({length:36},()=>[]),mask=Array(36).fill(0n),trace=[];
 for(const m of rows)if(m.viable&&m.signed.some(k=>sets[m.s].has(k))){per[m.s].push(m);mask[m.s]|=m.bit;}
 function arc(){
  while(true){const drops=Array(36).fill(0n);let n=0;
   for(let s=0;s<36;s++)for(const a of per[s])if(mask[s]&a.bit){for(let i=0;i<36;i++)if(i!==s&&!(mask[i]&a.compatible)){drops[s]|=a.bit;n++;break;}}
   if(!n)return;for(let s=0;s<36;s++)mask[s]&=~drops[s];
  }
 }
 function mixed(a,b){
  let blocked=0n;
  for(const x of a.S)for(const y of b.S)if(x!==y){
   blocked|=byShort.get(rep[add(x,y)])||0n;blocked|=byShort.get(rep[sub(x,y)])||0n;
  }
  return a.compatible&b.compatible&~blocked;
 }
 function live(s){return per[s].filter(a=>mask[s]&a.bit);}
 let ended=false;for(let iter=0;iter<roundLimit;iter++){
  arc();const z=mask.findIndex(m=>!m);if(z>=0)return {empty:z,trace};
  const order=Array.from({length:36},(_,i)=>i).filter(i=>!locked.includes(i)).sort((a,b)=>live(a).length-live(b).length||a-b).slice(0,pairWidth);
  const start=mask.slice();for(let i=1;i<order.length;i++)for(let j=0;j<i;j++){
   const s=order[j],u=order[i],as=live(s),bs=live(u);let am=0n,bm=0n,other=0n,compatible=0,feasible=0;
   for(const a of as)for(const b of bs){if(!(a.compatible&b.bit))continue;compatible++;const common=mixed(a,b);
    let ok=true;for(let v=0;v<36;v++)if(v!==s&&v!==u&&!(mask[v]&common)){ok=false;break;}
    if(ok){am|=a.bit;bm|=b.bit;other|=common;feasible++;}
   }
   const before=mask.slice();for(let v=0;v<36;v++)mask[v]&=v===s?am:v===u?bm:other;
   trace.push([iter,s,u,as.length,bs.length,compatible,feasible,mask.map((m,v)=>m!==before[v]?v:-1).filter(x=>x>=0)]);
   const fail=mask.findIndex(m=>!m);if(fail>=0)return {empty:fail,trace};
  }
  if(mask.every((m,s)=>m===start[s])){ended=true;break;}
 }
 arc();const z=mask.findIndex(m=>!m);if(z>=0)return {empty:z,trace};
 const keep=per.map((_,s)=>live(s).flatMap(m=>m.signed.filter(d=>sets[s].has(d))).sort((a,b)=>a-b));
 return {trace,keep,stable_for_selected_pairs:ended};
}
