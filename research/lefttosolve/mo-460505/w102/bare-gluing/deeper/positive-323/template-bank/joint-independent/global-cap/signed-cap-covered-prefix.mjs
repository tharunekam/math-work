import {rebuildNativeRows} from './native-quotient-enumeration.mjs';
import {solveCapPackingWithCover} from './cap-packing-with-covers.mjs';
import {ambient323} from './conditional-27-10-vector-hosts.mjs';

export function coveredNativeInput(cat,bank,possible,projection){
 const N=2187,g=ambient323(),allowed=projection.surviving_original_rows.map(r=>Uint8Array.fromBase64(r[2])),all=Array.from({length:36},()=>[]),fixed=[];
 const pairs=new Map(projection.fixed);
 rebuildNativeRows(cat,bank.supports,all.map(()=>new Set()),m=>{const k=m.id-1;if(allowed[m.support][k>>3]&(1<<(k&7)))all[m.support].push(m);});
 for(const [s,i]of pairs){const a=all[s];if(a.length!==1||a[0].id!==i)throw Error('nonunique fixed native model');fixed.push(a[0]);}
 const pools=all.map((rs,s)=>[s,rs]).filter(([s])=>!pairs.has(s)),forbidden=[];
 for(let d=1;d<N;d++)if(g.rep[d]===d){const k=N*d;if(!(possible[k>>3]&(1<<(k&7))))forbidden.push(d);}
 return {pools,fixed,forbidden,modelCount:all.reduce((n,ds)=>n+ds.length,0)};
}
export function partitionCoveredNative(input,budget,start,width,additional=[]) {
 const remove=new Set(additional.map(m=>m.support)),pools=input.pools.filter(([s])=>!remove.has(s)),fixed=[...input.fixed,...additional];
 const first=solveCapPackingWithCover(pools,fixed,input.forbidden,{branchIds:[],budget:1});
 const support=first.compulsory_geometry_support,src=pools.find(([s])=>s===support)[1],grouped=new Map();
 for(const r of src){const key=r.space.join(',')+'/'+r.short.join(',');if(!grouped.has(key))grouped.set(key,r.id);}
 const all=[...grouped.values()],chosen=all.slice(start,start+width),r=solveCapPackingWithCover(pools,fixed,input.forbidden,{branchIds:chosen,budget});
 return {fixed:fixed.map(m=>[m.support,m.id]),starts_at:start,ends_at:Math.min(all.length,start+width),mandatory_support:support,original_unfiltered_geometry_count:all.length,eligible_geometry_count:first.total_inequivalent_root_geometries,
   signed_native_options_in_projection:input.modelCount,known_nonshort_choices:input.forbidden.length,per_root_work_budget:budget,requested_representative_ids:chosen,outcomes:r.outcomes,deepest_partial:r.best};
}
