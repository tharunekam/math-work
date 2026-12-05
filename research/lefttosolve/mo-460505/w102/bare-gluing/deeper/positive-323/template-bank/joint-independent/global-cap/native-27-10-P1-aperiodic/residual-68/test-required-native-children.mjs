export function testRequiredNativeChildren(g, masks, required, model, options, api) {
 const physical=api.saturate(g,masks);
 if(physical.conflict)throw Error('ancestor already physically contradicted');
 if(api.hash(physical.slots)!==model.final_physical_sha256)throw Error('reconstructed ancestor physical flags differ');
 const init=api.seeds(g,options.original,5);if(init.direct)throw Error('ancestor directly exceeds capacity');
 let fragments=init.hulls;for(let i=0;i<5;i++){const r=api.grow(g,fragments);if(r.witness)throw Error('ancestor already exceeds capacity by translated fragments');fragments=r.refined;if(!r.stats.added_points)break;}
 const rows=[],s=required[0],ids=required[1];
 for(const id of ids){const h=options.bank[s].find(r=>r.id===id);if(!h)throw Error('missing original signed row');
  const D=new Int16Array(g.D);for(const[d,t]of h.cells){if(D[d]>=0&&D[d]!==t)throw Error('inconsistent selected child');D[d]=D[g.opp[d]]=t;}
  const gg={...g,D,hosts:[...g.hosts,h]},w=api.overflow(gg,fragments);
  if(w){rows.push({id,kind:'inherited capacity',witness:w});continue;}
  const tri=api.triangles(gg);
  if(tri.witnesses.length){rows.push({id,kind:'signed triangle',witness:tri.witnesses[0]});continue;}
  const sat=api.saturate(gg,physical.slots);
  if(sat.conflict){rows.push({id,kind:'physical contradiction',witness:sat.conflict});continue;}
  const roots=api.seeds(gg,options.original,5);if(roots.direct)throw Error('direct triangle escaped exhaustive screen');
  const levels=[roots.hulls];let killed=false,rounds=[];
  for(let l=0;l<4;l++){const r=api.grow(gg,levels[l]);rounds.push(r.stats);
   if(r.witness){function expand(k,j){const n=levels[k][j];if(n.source.kind!=='refined')return n;return {P:n.P,base:expand(k-1,n.source.base),operations:n.source.operations.map(o=>o.kind==='glue'?{...o,donor:expand(k-1,o.fragment)}:o)};}
    const proof={type:'glue',base:expand(l,r.witness.base),operations:r.witness.operations.map(o=>o.kind==='glue'?{...o,donor:expand(l,o.fragment)}:o),points:r.witness.points};
    rows.push({id,kind:'translated capacity',proof,independent:api.verify(gg,options.original,proof)});killed=true;break;}
   if(!r.stats.added_points)break;levels.push(r.refined);
  }
  if(!killed)rows.push({id,kind:'bounded unresolved',conditional_physical_sha256:api.hash(sat.slots),new_positives:sat.newPositive,new_exteriors:sat.newExterior,fragment_rounds:rounds});
 }
 return{fixed:g.hosts.map(h=>[h.support,h.id]),mandatory:s,original_ids:ids,ancestor_physical_sha256:model.final_physical_sha256,scientific_outcomes:rows,remaining:rows.filter(r=>r.kind==='bounded unresolved').map(r=>r.id)};
}
