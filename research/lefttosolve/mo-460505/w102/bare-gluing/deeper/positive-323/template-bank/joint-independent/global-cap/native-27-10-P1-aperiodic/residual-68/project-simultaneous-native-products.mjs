export function projectNativeExtension(A,previous,choices){
 const {g:root,R,full,old,p,api}=A,N=root.N,models=root.hosts.slice(),D=new Int16Array(root.D);
 for(const [s,id]of choices){const h=R[s].find(x=>x.id===id);if(!h)throw Error('Unknown native option');models.push(h);for(const[d,t]of h.cells){if(D[d]>=0&&D[d]!==t)throw Error('Inconsistent native signs');D[d]=D[root.opp[d]]=t;}}
 const g={...root,hosts:models,D},eligible=R.map((rows,s)=>{const h=models.find(x=>x.support===s);if(h)return[h];const group=old.physical.domains.find(v=>v[0]===s);if(!group)throw Error('Missing compulsory support');
 const ids=new Set(group[2].filter(i=>p.remaining[s].includes(i)));return rows.filter(x=>ids.has(x.id));}),positive=api.restrict(g,full.positive),out=api.complete(g,full.physical,positive,eligible,api);
 if(out.conflict)throw Error('Physical forward saturation differed from earlier receipt');const z=out.summary;if(z.final_physical_sha256!==previous.physical_sha256)throw Error('Inconsistent physical checksum');
 function has(m,d,t){const k=N*d+t;return !!(m[k>>3]&(1<<(k&7)));}
 const nonshort=new Set;for(let d=1;d<N;d++)if(d===g.rep[d]&&!has(out.positive,d,0))nonshort.add(d);
 const evidence=new Map;for(const e of out.evidence)evidence.set(e[5]*N+e[4],e);
 const empty=z.narrowest.filter(x=>x[1]===0).map(([s])=>{const r=[];for(const h of eligible[s]){const blocked=h.cells.find(([d,t])=>!has(out.positive,d,t));if(!blocked){if(api.geometry(g,[...models,h],nonshort))throw Error('Unsupported geometry exclusion');r.push([h.id,'vector geometry']);continue;}
 const[d,t]=blocked,arms=t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d],before=arms.find(x=>!has(positive,x,t));if(before!==undefined){r.push([h.id,'selected host restriction',before,t]);continue;}
 const e=evidence.get(Math.min(...arms)*N+t);if(!e)throw Error('No direct physical evidence for removed signed orbit');const[f,a,b,x]=e;if(out.physical[f*N+a]!==1||out.physical[f*N+b]!==1||out.physical[f*N+x]!==2||g.add(a,g.add(b,x))!==t)throw Error('Physical signed join failed');r.push([h.id,'physical signed line',...e]);}return{support:s,original_ids:eligible[s].map(h=>h.id),reasons:r};});
 return {condition:models.map(h=>[h.support,h.id]),fixed_pair:choices,earlier_physical_sha256:previous.physical_sha256,physical_sha256:z.final_physical_sha256,signed_sha256:z.positive_sha256,new_positives:z.new_positives,new_exteriors:z.new_exteriors,removed_orbits:z.extra_signed_orbits,empty,narrowest:z.narrowest,remaining:z.remaining};
}
