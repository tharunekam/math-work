export function sparseOriginalClauseImplications(g,lanes,clauses,result,isForbidden){
 const N=g.N,locals=new Map,post=new Map,model=[],edges=[],current=new Set(result.root_unary_consequences.map(q=>q[0]));
 function arms(k){if(!locals.has(k)){const d=Math.floor(k/N),t=k%N;locals.set(k,t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d]);}return locals.get(k);}
 function state(k,map){let covered=false;for(const d of arms(k)){const t=map?.get(d)??g.D[d];if(t===k%N)covered=true;else if(t>=0)return -1;}return covered?1:0;}
 for(const [s,rr]of lanes.entries()){const allowed=new Set(result.supports[s].remaining_ids);for(const h of rr)if(allowed.has(h.id)){
  const id=model.length,U=new Set;model.push({support:s,id:h.id,sign:new Map(h.cells),seen:new Set});
  for(const[d,t]of h.cells){const k=N*(t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)+t;if(!state(k,null))U.add(k);}
  for(const k of U){if(!post.has(k))post.set(k,[]);post.get(k).push(id);}
 }}
 for(const [i,c]of clauses.entries()){if(c.some(k=>state(k,null)<0))continue;
  const req=c.filter(k=>!state(k,null));if(req.length<2)continue;
  for(const ell of req){if(isForbidden(ell)||current.has(ell))continue;const prior=req.filter(x=>x!==ell),rare=prior.map(k=>post.get(k)||[]).sort((a,b)=>a.length-b.length)[0];
   for(const j of rare){const h=model[j];if(h.seen.has(ell)||state(ell,h.sign)!==0||!prior.every(k=>state(k,h.sign)===1))continue;
    h.seen.add(ell);edges.push([h.support,h.id,ell,i]);}
  }}
 return edges.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
}
