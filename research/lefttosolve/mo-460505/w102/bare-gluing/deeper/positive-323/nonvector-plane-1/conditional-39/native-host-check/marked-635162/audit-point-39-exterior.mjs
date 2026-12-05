import {readFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {auditTree} from '../marked-62/search-marked-62.mjs';
import {auditNativeTree} from '../marked-62/search-native-marked-62.mjs';
async function auditPoint39(read,inflateJson,auditSigned,auditNative){
 const prefix='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/conditional-39/native-host-check/';
 const read62=n=>read(prefix+'marked-62/'+n), other=n=>read(prefix+'marked-635162/'+n);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(p,msg)=>{if(!p)throw Error(msg)};
 const prev=await read(prefix+'frontier-four.json'),only=await other('unique-remaining-sum-62.json');
 need(eq(prev.verified_frontier.domain,[62,140,1233,1528]) && eq(only.remaining_top_level_signed_sums,[62]),'Original D1334 partition');
 const old140=await read(prefix+'conditional-140/summary.json'),old1233=await other('sum-1233-excluded.json'),old1528=await other('sum-1528-excluded.json');
 need(old140.native_tables.every(r=>r.status==='EXCLUDED') && eq(old140.native_tables.map(r=>r.native_id),[1449,1450,2817]),'140 receipt');
 need(eq(old1233.native_alternatives,[1158,2525,2526,3893,3894])&&old1233.status==='EXCLUDED_CONDITIONALLY','1233 native list');
 for(const c of old1233.newly_completed){const t=(await other(c.receipt)).tree;auditSigned(t,[]);need(t.status==='EXCLUDED','open 1233 tree');}
 need(eq(old1528.native_tables,[531,532,1899,1900,3267,3268]) && old1528.status==='EXCLUDED_CONDITIONALLY','1528 native list');
 for(const c of old1528.trees){auditSigned(c.tree,[]);need(c.tree.status==='EXCLUDED','open 1528 tree');}
 for(const [t,id] of [[1233,1158],[1528,531]]){
   const old=await read(prefix+'marked-629360/table-'+t+'-'+id+'.json');
   need(old.status==='EXCLUDED'&&old.native_id===id&&old.signed_sum===t&&old.signed_direction===1334&&old.required_point===39,'invalid earlier native receipt');
 }
 const part=await read62('d108-partition.json'),pack=await read62('d108-finite-packing-two.json'),s6=await read62('d108-native-support-6.json'),end=await read62('all-final-subtrees-closed.json');
 const tables=[];
 for(const id of [1379,1380,2748]){
   const root=part.models.find(r=>r.native_id===id),fallback=s6.find(r=>r.id===id).paths,coupled=(await read62('d108-coupled-native-'+id+'.json')).roots;
   const first=new Map(inflateJson(await read62('d108-wave-1-'+id+'.json'))),strong=new Map(inflateJson(await read62('d108-exterior-wave-'+id+'.json')));
   const waves=await read62('native-wave-'+id+'.json');
   const leaves={root:0,first:0,exterior:0,packing:0,support6:0,coupled:0,all_rows:0};
   const resolutions={signed_native_filtered:0,coupled_child:0,wave_complete:0,final_complete:0};
   const totals=[];
   for(const p of root.rows){
     const t=p.signed_sum;
     need(!totals.includes(t),'repeated original sum');totals.push(t);
     if(p.obstruction){leaves.root++;continue;}
     let tree=first.get(t);need(tree,'missing first tree');auditSigned(tree,[[108,t]]);
     if(tree.status==='EXCLUDED'){leaves.first++;continue;}
     tree=strong.get(t);need(tree,'missing exterior tree');auditSigned(tree,[[108,t]]);
     if(tree.status==='EXCLUDED'){leaves.exterior++;continue;}
     const finite=pack.trees.find(r=>r[0]===id&&r[1]===t);
     if(finite){auditSigned(finite[2],[[108,t]]);need(finite[2].status==='EXCLUDED','open finite tree');leaves.packing++;continue;}
     const filter=fallback.find(r=>r.t===t);need(filter,'no mandatory native census');
     if(filter.initial){leaves.support6++;continue;}
     const corr=coupled.find(r=>r.t===t);need(corr,'no coupled native result');
     if(corr.terminal){leaves.coupled++;continue;}
     need(corr.ids.length>0&&corr.ids.every(i=>filter.models.includes(i))&&eq(corr.rows.map(r=>r.native6),corr.ids),'incomplete native row partition');
     resolutions.signed_native_filtered+=filter.models.length-corr.ids.length;
     for(const c of corr.rows){
       if(c.terminal){resolutions.coupled_child++;continue;}
       const base=waves.find(r=>r.d108===t&&r.support6===c.native6);
       need(base,'missing native wave');auditNative(base);
       if(base.status==='EXCLUDED'){resolutions.wave_complete++;continue;}
       const final=end.all_12_previous_unresolved_now_closed.find(r=>r.table===id&&r.d108===t&&r.support6===c.native6);
       need(final,'missing final subtree');
       const file=await read62(final.receipt),last=file.tree||file;
       need(last.table===id&&last.d108===t&&last.support6===c.native6,'wrong terminal subtree');
       auditNative(last);need(last.status==='EXCLUDED'&&last.pending.length===0&&last.candidates.length===0,'pending terminal subtree');
       resolutions.final_complete++;
     }
     leaves.all_rows++;
   }
   need(root.candidate_count===totals.length&&Object.values(leaves).reduce((a,b)=>a+b,0)===totals.length,'D108 coverage mismatch');
   tables.push({native_support_1:id,initial_signed_values:totals.length,exclusions_by_stage:leaves,late_native_row_outcomes:resolutions});
 }
 return {specimen:323,plane:1,point:39,conclusion:'EXTERIOR',prior_D1334_candidates:prev.verified_frontier.domain,final_D1334:62,native_tables:tables,unaccounted_root_alternatives:0,ambient_solution:false};
}
const read=async p=>JSON.parse(readFileSync(p));
function inflateJson(r){
  const b=inflateSync(Buffer.from(r.zlib_base64,'base64'));
  if(b.length!==r.bytes || createHash('sha256').update(b).digest('hex')!==r.sha256)throw Error('Invalid compressed archive.');
  return JSON.parse(b);
}
console.log(JSON.stringify(await auditPoint39(read,inflateJson,auditTree,auditNativeTree),null,2));
