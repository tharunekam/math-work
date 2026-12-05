export function verifyClosedChildPartition(g,inputPhysical,parent,record,original,rawRows,api){
 const sat=api.saturate(g,inputPhysical);if(sat.conflict||api.hash(sat.slots)!==parent.final_physical_sha256)throw Error('irreproducible ancestor');
 const ids=parent.remaining[record.mandatory];if(JSON.stringify(ids)!==JSON.stringify(record.original_ids)||JSON.stringify(ids)!==JSON.stringify(record.scientific_outcomes.map(o=>o.id)))throw Error('original signed roster failure');
 const levels=[api.seeds(g,original,5).hulls];for(let k=0;k<5;k++){const z=api.grow(g,levels[k]);if(z.witness)throw Error('unexpected ancestor');levels.push(z.refined);if(!z.stats.added_points)break;}
 function expand(k,i){const n=levels[k][i];if(n.source.kind!=='refined')return n;return{P:n.P,base:expand(k-1,n.source.base),operations:n.source.operations.map(o=>o.kind==='glue'?{...o,donor:expand(k-1,o.fragment)}:o)};}
 const memo=new Map,receipts=[];
 for(const row of record.scientific_outcomes){if(row.kind==='bounded unresolved')continue;
  const h=rawRows[record.mandatory].find(m=>m.id===row.id),D=new Int16Array(g.D);
  for(const[d,t]of h.cells){if(D[d]>=0&&D[d]!==t)throw Error('physical row already clashes');D[d]=D[g.opp[d]]=t;}
  const gg={...g,D,hosts:[...g.hosts,h]},w=row.witness;
  if(row.kind==='inherited capacity'){
   if(!memo.has(w.index))memo.set(w.index,api.verifySource(g,original,expand(levels.length-1,w.index)));
   const initial=memo.get(w.index);if(w.initial.length!==initial.length||w.initial.some(p=>!initial.includes(p)))throw Error('wrong source points');
   receipts.push([row.id,row.kind,api.capacity(gg,initial,w.joins)]);
  }else if(row.kind==='translated capacity'){receipts.push([row.id,row.kind,api.verify(gg,original,row.proof)]);}
  else if(row.kind==='physical contradiction'){receipts.push([row.id,row.kind,api.physical(gg,sat.slots,w)]);}
  else if(row.kind==='signed triangle'){
   const [a,b,c]=w.noncollinear_seed,s=gg.add(gg.add(a,b),c);if(new Set([a,b,c]).size!==3||![gg.sub(a,b),gg.sub(a,c),gg.sub(b,c)].some(d=>D[d]>=0&&D[d]!==s))throw Error('original triangle is not provably noncollinear');
   if(w.reason==='28-point plane')receipts.push([row.id,row.kind,api.capacity(gg,[a,b,c],w.parents)]);
   else {const P=new Set([a,b,c]);for(const[x,y,z]of w.parents){if(!P.has(x)||!P.has(y)||x===y||D[gg.sub(x,y)]!==gg.add(gg.add(x,y),z))throw Error('invalid small-subsystem line');P.add(z);}
    if(P.size>=27||[...P].some(x=>[...P].some(y=>x!==y&&(D[gg.sub(x,y)]<0||!P.has(gg.sub(D[gg.sub(x,y)],gg.add(x,y)))))))throw Error('incomplete small subsystem');
    receipts.push([row.id,'closed proper noncollinear subsystem',P.size]);}
  }else throw Error('unsupported rejection kind');
 }
 const open=record.scientific_outcomes.filter(r=>r.kind==='bounded unresolved').map(r=>r.id);
 if(JSON.stringify(open)!==JSON.stringify(record.remaining)||open.length+receipts.length!==ids.length)throw Error('partial coverage');
 return{fixed:record.fixed,support:record.mandatory,recorded_native_ids:ids,replayed:receipts,remaining:open};
}