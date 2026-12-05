import {rebuildNativeRows} from './native-quotient-enumeration.mjs';
import {ambient323} from './conditional-27-10-vector-hosts.mjs';
import {buildNativeArcs,pruneNativeArcs} from './projective-native-arc-postings.mjs';
import {compulsorySupportPairs} from './projective-required-support-pairs.mjs';

export function prepareNativeCases(catalogue,bank,conditional){
 const all=Array.from({length:36},()=>[]),masks=conditional.kept_native.map(r=>Uint8Array.fromBase64(r[2]));
 rebuildNativeRows(catalogue,bank.supports,all.map(()=>new Set()),m=>{const j=m.id-1;if(masks[m.support][j>>3]&(1<<(j&7)))all[m.support].push(m);});
 if(all.reduce((a,r)=>a+r.length,0)!==24302||all[19].length!==72||all[27].length!==1)throw Error('bad conditional domain');
 return {all,g:ambient323()};
}
export function projectRequiredPairs(env,original,id){
 const decoded=new Map(original.compulsory_signed_domains.map(([s,n,data])=>[s,Uint8Array.fromBase64(data)])),{all,g}=env;
 if(original.condition[1][1]!==id||decoded.size!==34)throw Error('wrong secondary partition');
 const pools=all.map((ds,s)=>s===19?ds.filter(x=>x.id===id):s===27?ds:ds.filter(m=>{const k=m.id-1;return decoded.get(s)[k>>3]&(1<<(k&7));}));
 if(pools[19].length!==1||pools[27].length!==1)throw Error('missing fixed support');
 const fixedShorts=[1,...pools[19][0].short,...pools[27][0].short],graph=buildNativeArcs(g,pools,fixedShorts);
 const arc=pruneNativeArcs(graph,pools.map(x=>x.map(m=>m.id)));
 const joint=arc.empty===undefined?compulsorySupportPairs(g,graph,arc.keep,[19,27],3,3):null;
 const obstruction=arc.empty!==undefined||joint?.empty!==undefined,keep=obstruction?null:joint.keep;
 function mask(ds,s){const bits=new Uint8Array(Math.ceil((ds.at(-1)||0)/8));for(const id of ds)bits[(id-1)>>3]|=1<<((id-1)&7);return [s,ds.length,bits.toBase64()];}
 return {specimen:323,fixed:[[27,10],[19,id]],original_projection:'fd1d88b63e4a5eaaee4baba547589dd0897f88db',necessary_root_domain:'083c8cf25ec082ef3ef53ede864a8a7fe5878c88',arc_source:'59ffcf53f4617d2df5df91df953ccbc6357d82f7',support_pair_source:'b5e0166690fba87c361b86da4e39b4a25e132801',before:pools.map(x=>x.length),arc_rounds:arc.steps,arc_signed_sizes:arc.keep?.map(a=>a.length)??null,required_pairs:joint?.trace??[],empty_compulsory_support:obstruction?arc.empty??joint.empty:null,final_signed_sizes:keep?.map(x=>x.length)??null,final_signed_total:keep?.reduce((a,x)=>a+x.length,0)??0,surviving_original_rows:keep?.map(mask)??null};
}
