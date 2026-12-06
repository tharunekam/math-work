// Apply independently checked signed implications to the actual physical tables of every native row.
export function nativeSignedConsequences(g,rosters,globalMask,batches,equiv){
 const N=g.N,has=(d,t)=>!!(globalMask[(d*N+t)>>3]&(1<<((d*N+t)&7))),axes=(d,t)=>t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d],norm=(d,t)=>Math.min(...axes(d,t))*N+t;
 const direct=new Set(),rules=new Map(),unaryGlobal=[];
 for(const b of batches){for(const[d,t]of b.direct_new_signed_families)direct.add(norm(d,t));for(const block of b.chunks)for(const a of block.proved)for(const y of a.implied){const x=norm(a.code/N|0,a.code%N),k=norm(y/N|0,y%N);if(!rules.has(x))rules.set(x,new Set);rules.get(x).add(k);}}
 const native=new Map;for(let s=0;s<g.initial.length;s++)for(const d of [...g.initial[s].axes,g.initial[s].hole])native.set(d,s);
 const invalid=[],affected=[],removed=rosters.map(()=>new Set),shortToPeers=new Map;for(const [a,b]of equiv){shortToPeers.set(a,b);shortToPeers.set(b,a);}
 for(const rr of rosters)for(const h of rr){
  const seeded=new Set(h.cells.map(([d,t])=>norm(d,t)));for(const[k]of rules){const d=k/N|0,t=k%N;if(g.D[d]===t)seeded.add(k);}const failures=[...seeded].filter(k=>direct.has(k));if(failures.length){invalid.push({support:h.support,id:h.id,reason:'direct signed exclusion',chain:[failures[0]]});removed[h.support].add(h.id);continue;}
  if(![...seeded].some(k=>rules.has(k)))continue;
  const stamps=new Map([...seeded].map(k=>[k,null])),todo=[...seeded],table=new Map(h.cells),long=new Map,short=new Set([1,...h.short]),shape=new Set(h.space);for(const d of [...short])if(shortToPeers.has(d))short.add(shortToPeers.get(d));
  const sums=new Map;for(const[d,t]of h.cells)if(t){for(const a of [...axes(d,t),g.rep[t]])long.set(a,norm(d,t));sums.set(g.rep[t],norm(d,t));}
  for(const d of short)table.set(d,0);
  function reason(k){const a=[];for(let i=k;i!==null&&i!==undefined;i=stamps.get(i))a.unshift(i);return a;}
  let conflict=null;const proved=[];
  for(let at=0;at<todo.length&&!conflict;at++)for(const k of rules.get(todo[at])||[]){if(stamps.has(k))continue;stamps.set(k,todo[at]);todo.push(k);proved.push(k);const d=k/N|0,t=k%N,arms=axes(d,t),sup=t?[...arms,g.rep[t]]:arms;
   if(direct.has(k)||arms.some(a=>has(a,t))){conflict=['previously excluded signed value',k];break;}
   const disagrees=arms.find(a=>(g.D[a]>=0&&g.D[a]!==t)||(table.has(a)&&table.get(a)!==t));if(disagrees!==undefined){conflict=['different signed values on same physical axis',k,disagrees];break;}
   for(const a of arms)table.set(a,t);
   if(t){
    if(sup.some(a=>short.has(a))){conflict=['nonshort axis required short',k,sup.find(a=>short.has(a))];break;}
    if(sup.some(a=>shape.has(a))&&sup.some(a=>!shape.has(a))){conflict=['compulsory vector host meets fixed host on a nonshort axis but extends beyond it',k];break;}
    if(sums.has(g.rep[t])&&sums.get(g.rep[t])!==k){conflict=['different long line orbits have the same projective hole',k,sums.get(g.rep[t])];break;}
    const nativeHits=new Set(sup.filter(a=>native.has(a)).map(a=>native.get(a)));if(nativeHits.size>1){conflict=['forced vector host would contain two disjoint native projective lines',k];break;}
    sums.set(g.rep[t],k);for(const a of sup)long.set(a,k);
   }else{
    short.add(d);if(shortToPeers.has(d))short.add(shortToPeers.get(d));const forbidden=[...short].find(a=>long.has(a)||g.D[a]>0||has(a,0));if(forbidden!==undefined){conflict=['implied short direction must be nonshort',k,forbidden];break;}
    const Q=[...short];for(let j=1;j<Q.length&&!conflict;j++)for(let i=0;i<j;i++){const a=Q[i],b=Q[j],c=[g.rep[g.add(a,b)],g.rep[g.sub(a,b)]].find(x=>short.has(x));if(c!==undefined){conflict=['three required shorts collinear',k,a,b,c];break;}}
   }}
  if(proved.length)affected.push([h.support,h.id,proved]);if(conflict){invalid.push({support:h.support,id:h.id,reason:conflict[0],chain:reason(conflict[1]),additional:conflict.slice(2),all_positive:proved});removed[h.support].add(h.id);}
 }
 return{rules:[...rules].map(([a,b])=>[a,[...b]]),direct:[...direct],invalid,affected,removed:removed.map(v=>[...v])};
}
