export function screenNativeClauses(g, rows, clauses, previouslyForbidden) {
 const N=g.N, roots=g.D, groups=[], main=new Map, almost=new Map, allKeys=new Set, basis=new Map, unary=new Map;
 function orbit(k){if(!basis.has(k)){const d=Math.floor(k/N),t=k%N,a=t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d];if(d!==g.rep[d]||Math.min(...a)!==d||new Set(a).size!==a.length)throw Error('Invalid canonical signed literal '+k);basis.set(k,{t,a});}return basis.get(k);}
 function key(d,t){return N*(t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)+t;}
 function tag(keys){return keys.slice().sort((a,b)=>a-b).join(',');}
 function add(map,key,value){if(!map.has(key))map.set(key,[]);map.get(key).push(value);}
 function value(q,host){const {t,a}=orbit(q);let set=false;for(const d of a){const v=host&&host.tab.has(d)?host.tab.get(d):roots[d];if(v<0)continue;if(v!==t)return -1;set=true;}return set?1:0;}
 // A complete prohibition is matched directly. Deleting one literal makes an implication.
 for(let i=0;i<clauses.length;i++){const c=clauses[i];if(!c.length||new Set(c).size!==c.length)throw Error('Invalid prohibition');for(const k of c){orbit(k);allKeys.add(k);}
  if(c.some(k=>value(k,null)<0))continue;const residue=c.filter(k=>!value(k,null));if(!residue.length)return {root_contradiction:i,original_clause:c};
  add(main,tag(residue),i);if(residue.length===1){if(!unary.has(residue[0]))unary.set(residue[0],i);continue;}for(const k of residue)add(almost,tag(residue.filter(v=>v!==k)),[k,i]);}
 // The same mandatory support must have a model under any globally possible literal.
 const allForbidden=new Set;
 for(const [support,lane] of rows.entries()){const kept=[],rejected=[],byNear=new Map;for(const h of lane){const tab=new Map(h.cells),H={support:h.support,id:h.id,tab};if(h.cells.some(([d,t])=>roots[d]>=0&&roots[d]!==t))throw Error('Initial conditional bank contains inconsistent chosen host');
   // Six genuinely new orbit values suffice for a normal 13-cell native table.
   const added=[...new Set(h.cells.map(([d,t])=>key(d,t)).filter(k=>!value(k,null)))].sort((a,b)=>a-b);if(added.length>8)throw Error('Unexpected normalized native width');const subsets=[''];for(const k of added){const l=subsets.length;for(let j=0;j<l;j++)subsets.push(subsets[j]?subsets[j]+','+k:String(k));}
   const complete=subsets.flatMap(q=>main.get(q)||[]);if(complete.length){if(complete.some(i=>!clauses[i].every(k=>value(k,H)===1)))throw Error('False full conjunction');rejected.push([h.id,complete]);continue;}
   // Keep one concrete original clause for each excluded value in this row.
   const missing=new Map;for(const t of subsets)for(const [k,i]of almost.get(t)||[]){if(unary.has(k)||previouslyForbidden(k)||missing.has(k)||value(k,H)!==0)continue;const clause=clauses[i];if(clause.some(x=>x!==k&&value(x,H)!==1))throw Error('False partial conjunction');missing.set(k,i);}
   H.missing=missing;kept.push(H);for(const k of missing.keys())add(byNear,k,h.id);
  }
  // A signed incompatibility or a witnessed implication must cover every retained row.
  const impossible=[];for(const[k,users]of byNear){if(previouslyForbidden(k))continue;if(kept.some(H=>!H.missing.has(k)&&value(k,H)!==-1))continue;
   const required=kept.map(H=>H.missing.has(k)?[H.id,H.missing.get(k)]:[H.id,'physical native sign conflict']);impossible.push({literal:k,required,near_count:users.length});allForbidden.add(k);}
  groups.push({support,prior:lane.length,remaining:kept.length,remaining_ids:kept.map(h=>h.id),directly_rejected:rejected,forced_literal_absences:impossible,near_targets:byNear.size,matched_near_assignments:[...byNear.values()].reduce((n,a)=>n+a.length,0)});
 }
 return{clauses_checked:clauses.length,canonical_keys:allKeys.size,root_unary_consequences:[...unary],empty_compulsory_supports:groups.filter(q=>q.remaining===0).map(q=>q.support),direct_native_rejections:groups.reduce((n,q)=>n+q.directly_rejected.length,0),newly_unsupported_literals:[...allForbidden].sort((a,b)=>a-b),supports:groups};
}

export function independentlyCheckNativeMatches(g,lanes,raw,result,previouslyForbidden) {
 const N=g.N,keys=new Map,posting=new Map,entries=[],removed=new Set,implications=new Map;
 function axes(k){if(!keys.has(k)){const d=(k/N)|0,t=k%N;keys.set(k,t?[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]:[d]);}return keys.get(k);}
 function canonical(d,t){return (t?Math.min(d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]):d)*N+t;}
 function state(k,h){const t=k%N;let found=false;for(const a of axes(k)){let v=g.D[a];const own=h?.vals?.get(a);if(own!==undefined)v=own;if(v===t)found=true;else if(v>=0)return -1;}return found?1:0;}
 for(const [s,lane]of lanes.entries())for(const row of lane){const j=entries.length,h={row,s,vals:new Map(row.cells)};entries.push(h);for(const k of new Set(row.cells.map(([d,t])=>canonical(d,t)))){if(state(k,null)!==0)continue;if(!posting.has(k))posting.set(k,[]);posting.get(k).push(j);}}
 // Independent direction of enumeration: intersect postings for every clause and every deletion.
 const normalized=raw.map(c=>c.some(k=>state(k,null)<0)?null:c.filter(k=>state(k,null)===0)),units=new Set(normalized.filter(c=>c&&c.length===1).map(v=>v[0]));if(normalized.some(c=>c&&c.length===0)){if(result.root_contradiction===undefined)throw Error('Unreported direct conflict at root');return{root_contradiction:true};}
 function match(terms){const ids=terms.map(k=>posting.get(k)||[]).sort((a,b)=>a.length-b.length)[0];if(!ids)return entries.map((_,i)=>i);return ids.filter(j=>terms.every(k=>state(k,entries[j])===1));}
 for(const c of normalized)if(c)for(const i of match(c))removed.add(i);
 for(const [i,c]of normalized.entries()){if(!c||c.length<2)continue;for(let z=0;z<c.length;z++){const k=c[z];if(units.has(k)||previouslyForbidden(k))continue;const premise=c.filter((_,j)=>j!==z);for(const id of match(premise)){if(removed.has(id)||state(k,entries[id])!==0)continue;if(!implications.has(k))implications.set(k,new Set);implications.get(k).add(id);}}}
 const bySupport=lanes.map(()=>[]);for(let id=0;id<entries.length;id++)if(!removed.has(id))bySupport[entries[id].s].push(id);
 // All reported support/literal failures are reconstructed from these posting intersections.
 const certified=[];for(const[k,set]of implications){for(let s=0;s<lanes.length;s++){if(!bySupport[s].some(i=>set.has(i)))continue;if(bySupport[s].every(i=>set.has(i)||state(k,entries[i])===-1))certified.push([s,k]);}}
 const expected=result.supports.flatMap(rr=>rr.forced_literal_absences.map(q=>[rr.support,q.literal]));
 const reorder=a=>a.map(x=>x.join(',')).sort().join('|');if(reorder(certified)!==reorder(expected))throw Error('Posting lists and per-host subsets disagree on support failures');
 const rej=[...removed].map(i=>[entries[i].s,entries[i].row.id]),old=result.supports.flatMap(rr=>rr.directly_rejected.map(q=>[rr.support,q[0]]));if(reorder(rej)!==reorder(old))throw Error('Duplicate methods disagree on rejected native placements');
 return {recomputed_direct:rej.length,matched_conditioned_assignments:[...implications.values()].reduce((n,S)=>n+S.size,0),fully_exhausted_support_implications:certified,root_singletons:units.size};
}

export function nativeProjectionAfterClauses(g,rosters,result,isForbidden,hash) {
 const N=g.N,before=new Uint8Array(Math.ceil(N*N/8)),after=new Uint8Array(before.length),required=new Set,remaining=result.supports.map(s=>new Set(s.remaining_ids)),mask=(a,d,t)=>{const k=d*N+t;a[k>>3]|=1<<(k&7);},has=(a,d,t)=>{const k=d*N+t;return !!(a[k>>3]&(1<<(k&7)));};
 for(const h of g.initial)for(const d of [...h.axes,h.hole])required.add(d);if(required.size!==144)throw Error('Invalid native base supports');
 for(const rr of rosters)for(const h of rr)for(const[d,t]of h.cells){mask(before,d,t);if(remaining[h.support].has(h.id))mask(after,d,t);}
 const absent=[],lostShort=[];
 for(let d=1;d<N;d++)if(g.rep[d]===d)for(let t=0;t<N;t++){if(!has(before,d,t)||has(after,d,t))continue;if(!t){lostShort.push(d);continue;}const arms=[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]].sort((a,b)=>a-b);if(arms[0]!==d)continue;if(arms.some(x=>has(after,x,t)||!has(before,x,t)))throw Error('Partial native loss');const cut=[...arms,g.rep[t]].filter(q=>required.has(q));if(!cut.length)throw Error('No compulsory support accounts for lost orbit');if(!isForbidden(d*N+t))absent.push({d,t,arms,must_use:cut});}
 return {native_positive_before:hash(before),native_positive_after:hash(after),entire_long_orbits_lost:absent,zero_cells_requiring_separate_nonnative_analysis:lostShort};
}
