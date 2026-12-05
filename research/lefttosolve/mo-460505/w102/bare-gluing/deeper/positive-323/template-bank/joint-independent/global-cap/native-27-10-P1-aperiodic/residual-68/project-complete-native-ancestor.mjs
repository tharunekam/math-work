export function projectCompleteNativeAncestor(g,initial,positive,rawRows,api) {
 const sat=api.saturate(g,initial);
 if(sat.conflict)return{conflict:sat.conflict,initial_physical_sha256:api.hash(initial)};
 const projection=api.project(g,sat.slots,positive),mask=projection.positive,allows=(d,t)=>!!(mask[(g.N*d+t)>>3]&(1<<((g.N*d+t)&7))),nonshort=new Set;
 for(let d=1;d<g.N;d++)if(d===g.rep[d]&&!allows(d,0))nonshort.add(d);
 const rows=rawRows.map((rr,s)=>{const fixed=g.hosts.find(q=>q.support===s);
   return rr.filter(h=>(!fixed||h.id===fixed.id)&&h.cells.every(([d,t])=>allows(d,t))&&(fixed||api.geometry(g,[...g.hosts,h],nonshort)));
 });
 const narrow=rows.map((r,s)=>[s,r.length]).filter(([s])=>!g.hosts.some(h=>h.support===s)).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
 return{conflict:null,summary:{initial_physical_sha256:api.hash(initial),final_physical_sha256:api.hash(sat.slots),initial_positive_sha256:api.hash(positive),positive_sha256:api.hash(mask),new_positives:sat.newPositive,new_exteriors:sat.newExterior,rank_distribution:sat.ranks,extra_signed_orbits:projection.evidence.length,extra_short_directions:projection.evidence.filter(x=>x[4]===0).length,prior_incomplete_orbit_cells:projection.initiallyInvalid,empty_signed_directions:projection.emptyAxes,remaining:rows.map(rr=>rr.map(h=>h.id)),narrowest:narrow.slice(0,6)},physical:sat.slots,positive:mask,evidence:projection.evidence};
}
