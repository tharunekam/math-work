import {anchoredPencils} from './native-conditional-ledger.mjs';
import {promoteMarkedPlane} from './conditional-native-certified-fragments.mjs';
import {conditionalAllPlaneMask,filterConditionalNativeRows} from './project-all-conditional-planar-cells.mjs';

// Input anchors contain the independently known pair-specific pencil checksum.
// Geographic indices 0 and 2 are alternately promoted to retain all fragments.
export function projectEnrichedSecondary(g,root,record,rootPhysical,bare,rows,scope,sha) {
 const fixed=[root,record.model],first=anchoredPencils(g,{K:g.K,st:g.st},[root],'69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e',sha);
 const pair=anchoredPencils(g,first.state,fixed,record.leaf.physical_sha256,sha);
 const input=new Uint8Array(rootPhysical);for(let k=0;k<input.length;k++){const a=input[k],b=pair.state.physical[k];if(a&&b&&a!==b)return {outcome:'incompatible prior signed-pair and marked-ancestor point statuses',index:k,labels:[a,b]};if(b)input[k]=b;}
 const marked=promoteMarkedPlane(g,pair.state,input,bare,fixed,sha,[931,934,1018,1419,2150,2049,2087,212]);
 const common={fixed:fixed.map(m=>[m.support,m.id]),previous_full_checked_pair_sha256:record.leaf.physical_sha256,marked_exterior_source:'afae95cf7c27e54b74c430f6870f3df4ea2c6c58',ancestor_physical_sha256:sha(rootPhysical),chart_steps:marked.steps};
 if(marked.conflict)return {...common,outcome:'physical contradiction',conflict:marked.conflict,chart:marked.chart??null};
 const result=conditionalAllPlaneMask(g,marked.physical),slim=filterConditionalNativeRows(rows,scope,result.mask),narrow=slim.filter(r=>!fixed.some(m=>r[0]===m.support)).sort((a,b)=>a[2].length-b[2].length||a[0]-b[0])[0];
 const domains=slim.map(([s,n,ids,cut])=>{const b=new Uint8Array(Math.ceil((ids.at(-1)||0)/8));for(const i of ids)b[(i-1)>>3]|=1<<((i-1)&7);return [s,n,ids.length,b.toBase64()];});
 return {...common,outcome:narrow[2].length?'bounded unresolved':'empty compulsory native support',narrowest:[narrow[0],narrow[2]],complete_empty_supports:slim.filter(r=>!r[2].length).map(r=>[r[0],r[3]]),signed_supports:domains,source_physical_sha256:sha(marked.physical),signed_mask_sha256:sha(result.mask),positive_exterior_triples:result.evaluations,stable:marked.stable,physical:marked.physical,state:marked.state};
}
