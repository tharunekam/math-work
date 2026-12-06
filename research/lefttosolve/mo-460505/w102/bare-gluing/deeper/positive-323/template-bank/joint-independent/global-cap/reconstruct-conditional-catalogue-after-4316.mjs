export function buildConditionalDomain(g,C,root,roster,directAbsolute,horn,projected,prior,bridge,latestClosed,api){
 const N=g.N,positive=api.inflate(root.positive_mask_zlib_base64);
 for(let i=0;i<positive.length;i++)positive[i]&=~(directAbsolute[i]|horn[i]);
 const clear=(d,t)=>{const i=d*N+t;positive[i>>3]&=~(1<<(i&7));},has=(d,t)=>!!(positive[(d*N+t)>>3]&(1<<((d*N+t)&7)));
 for(const stage of projected.stages)for(const w of stage.witnesses)for(const d of w[6])clear(d,w[4]);
 if(api.hash(positive)!==projected.positive_signed_sha256)throw Error('Invalid marked projection baseline');
 for(const s of prior.stages)for(const o of s.wholly_new_signed_orbits)for(const d of o.axes)clear(d,o.t);
 if(api.hash(positive)!==roster.root_signed_sha256)throw Error('Incorrect 24158-row starting mask');
 const open=new Set(roster.remaining_68);let R=api.rebuild(g,C,root.kept_native).map(rr=>rr.filter(h=>(h.support!==19||open.has(h.id))&&!(h.support===1&&h.id===1812)&&h.cells.every(([d,t])=>has(d,t))));
 if(R.flat().length!==24158)throw Error('Incorrect subsidiary native domain size');const gone=new Set;
 for(const stage of bridge.stages){for(const[s,i]of stage.removed_rows)gone.add(s+','+i);for(const o of stage.wholly_new_signed_orbits)for(const d of o.axes)clear(d,o.t);}
 if(api.hash(positive)!==bridge.final_positive_sha256)throw Error('Incorrect recovered mask after 37 published deletions');
 R=R.map(rr=>rr.filter(h=>!gone.has(h.support+','+h.id)));if(R.flat().length!==24121)throw Error('Incorrect 24121-row starting set');
 for(const id of latestClosed)R[19]=R[19].filter(h=>h.id!==id);
 if(R.some((rr,s)=>rr.some(h=>h.support!==s||!h.cells.every(([d,t])=>has(d,t)))))throw Error('Unexpected inactive row');
 return {g,rows:R,positive};
}
