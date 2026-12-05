export function nativeHostOrbitLosses(g,catalogue,rosters,mask,eliminations){
 const {N,rep,add,sub,opp}=g,owner=new Map;
 for(let s=0;s<catalogue.specification.length;s++){
  const X=catalogue.specification[s].map((i,j)=>3*catalogue.rows[i].reduce((n,v)=>3*n+v,0)+(catalogue.phases[i]+(j===2?1:0))%3),v=add(add(X[0],X[1]),X[2]);
  for(const d of [rep[sub(X[0],X[1])],rep[sub(X[1],X[2])],rep[sub(X[2],X[0])],rep[v]]){if(owner.has(d))throw Error('repeated native support direction');owner.set(d,s);}
 }
 const stages=[];
 for(const [reason,eliminated]of eliminations){
  const gone=new Set(eliminated.map(([s,k])=>s+','+k)),removed=rosters.flat().filter(h=>gone.has(h.support+','+h.id)),next=rosters.map(R=>R.filter(h=>!gone.has(h.support+','+h.id)));
  const remaining=new Set(next.flat().flatMap(h=>h.cells.map(([q,t])=>N*q+t))),orbits=new Map;
  for(const h of removed)for(const[d,t]of h.cells){if(!t)continue;const axes=[d,rep[add(d,t)],rep[sub(d,t)]].sort((a,b)=>a-b);
   if(axes.some(q=>remaining.has(q*N+t)))continue;const hit=[...axes,rep[t]].filter(k=>owner.has(k));if(!hit.length)continue;
   const tag=axes[0]*N+t;if(!orbits.has(tag))orbits.set(tag,{t,axes,native_forced_by:hit.map(k=>[k,owner.get(k)]),previous_hosts:[]});orbits.get(tag).previous_hosts.push([h.support,h.id,d]);
  }
  const fresh=[];for(const o of orbits.values()){const bits=o.axes.map(d=>d*N+o.t);if(bits.every(k=>mask[k>>3]&(1<<(k&7))))fresh.push(o);for(const k of bits)mask[k>>3]&=~(1<<(k&7));}
  stages.push({reason,removed_rows:removed.map(h=>[h.support,h.id]),remaining_native:next.map(R=>R.length),wholly_new_signed_orbits:fresh,native_orbits_disappearing:orbits.size});rosters=next;
 }
 return {stages,mask};
}
