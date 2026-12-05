export function replayFullNativeProjection(A,record,api) {
 const {g:root,R,full,old,p}=A,N=root.N,models=root.hosts.slice(),D=new Int16Array(root.D);
 for(const [s,id]of record.fixed_pair){const h=R[s].find(q=>q.id===id);if(!h)throw Error('Missing signed native source');for(const[d,t]of h.cells){if(D[d]>=0&&D[d]!==t)throw Error('Conflicting chosen native signs');D[d]=D[root.opp[d]]=t;}models.push(h);}
 if(JSON.stringify(record.condition)!==JSON.stringify(models.map(h=>[h.support,h.id])))throw Error('Wrong extension');
 const g={...root,D,hosts:models},before=api.restrict(g,full.positive),has=(d,t)=>!!(before[(d*N+t)>>3]&(1<<((d*N+t)&7))),oldNonshort=new Set;
 for(let d=1;d<N;d++)if(d===g.rep[d]&&!has(d,0))oldNonshort.add(d);
 for(const option of [...record.empty].sort((a,b)=>a.original_ids.length-b.original_ids.length||a.support-b.support)){
  const s=option.support,prior=old.physical.domains.find(q=>q[0]===s),ids=R[s].filter(h=>prior[2].includes(h.id)&&p.remaining[s].includes(h.id)).map(h=>h.id);
  if(JSON.stringify(ids)!==JSON.stringify(option.original_ids)||JSON.stringify(ids)!==JSON.stringify(option.reasons.map(q=>q[0])))throw Error('Incomplete forced support');
  const needed=new Map,literals=[],cases=[];let ok=true;
  for(const row of option.reasons){const [id,kind,...v]=row,h=R[s].find(q=>q.id===id),geom=api.explain(g,models,h,oldNonshort);
   if(geom){if(api.geometry(g,[...models,h],oldNonshort))throw Error('Geometry checks disagree');cases.push([id,'geometry',geom]);continue;}
   if(kind==='vector geometry'){ok=false;break;}
   if(kind==='selected host restriction'){const[d,t]=v,poss=h.cells.filter(([a,x])=>x===t).some(([a])=>(t?[a,g.rep[g.add(a,t)],g.rep[g.sub(a,t)]]:[a]).includes(d));if(!poss||has(d,t))throw Error('Incorrect signed precondition');cases.push(row);continue;}
   if(kind!=='physical signed line')throw Error('Unrecognized physical reason');
   const[f,a,b,x,t,first]=v,axes=t?[g.rep[g.sub(a,b)],g.rep[g.sub(a,x)],g.rep[g.sub(b,x)]]:[g.rep[g.sub(a,b)]];
   if(new Set([a,b,x]).size!==3||g.add(g.add(a,b),x)!==t||Math.min(...axes)!==first||!h.cells.some(([d,v])=>v===t&&axes.includes(d)))throw Error('False signed triple');
   for(const [pt,label]of[[a,1],[b,1],[x,2]]){if(!needed.has(f))needed.set(f,new Set);needed.get(f).add(pt);literals.push([f,pt,label]);}cases.push(row);
  }if(!ok)continue;
  const rev=api.reverse(g,full.physical,[...needed].map(([f,rr])=>[f,[...rr]])),found=new Map(rev.flatMap(g=>g.needed.map(([x,v])=>[N*g.fragment+x,v])));if(literals.some(([f,x,v])=>found.get(N*f+x)!==v))throw Error('A signed literal lacks independent proof');
  return {condition:record.condition,forced_support:s,original_ids:ids,cases,reverse_physical_proofs:rev,physical_initial:api.hash(full.physical),stage_positive:api.hash(before)};
 }throw Error('No support fully verified by geometric and explicit physical alternatives');
}
