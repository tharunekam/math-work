import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { loadEnvironment } from './screen-required-1352.mjs';
export async function checkClosedWorld(G,io,world,checkTerminal,incompatible,checkLeaf) {
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),need=(b,m)=>{if(!b)throw Error(m);};
 const root=['7:1352','19:'+world],plan=await io('next-mark/partition-143.json'),q=plan.cases.find(x=>x.secondary===world);
 need(q,'missing selected root');const saved=await io('third-physical/row-'+world+'/complete.json');
 need(same(root,saved.root)&&saved.mandatory===q.chosen.support,'initial root');
 const queue=[],seen=new Set(),totals={nodes:0,full_signed_rows:0,structural_candidates:0,direct_joins:0,translated_joins:0,forced_lines:0,physical_terminals:0};
 let nextRaw=[];
 for(const [p,ref] of saved.raw_sources){
   const block=await io(p,ref);need(same(block.under,root)&&block.required===q.chosen.support&&block.offset===nextRaw.length,'chunk boundary');
   nextRaw.push(...block.records);
 }
 queue.push({prefix:root,mark:q.chosen.support,records:nextRaw,expected:saved.remaining});
 while(queue.length){
   const {prefix,mark,records,expected}=queue.shift(),key=prefix.join('/');
   need(!seen.has(key)&&!prefix.some(k=>Number(k.split(':')[0])===mark),'repeated split');seen.add(key);
   const ids=G.nativeIds[mark].filter(id=>!incompatible(G,prefix.concat(mark+':'+id)));
   need(same(ids,records.map(r=>r[0])),'the original signed-domain disjunction is incomplete');
   totals.nodes++;totals.full_signed_rows+=G.nativeIds[mark].length;totals.structural_candidates+=ids.length;
   const live=[];
   for(const [id,r] of records){
     const hosts=prefix.concat(mark+':'+id);
     if(r.direct){const joins=checkTerminal(G,hosts,r.direct);need(joins===r.verified_joins,'direct joining geometry');totals.direct_joins+=joins;totals.physical_terminals++;}
     else if(r.proof){const checks=checkLeaf(G,hosts,r.proof);need(same(checks,r.checked),'translated signed line proof');totals.translated_joins+=checks.joins;totals.forced_lines+=checks.extra_inferred_lines;totals.physical_terminals++;}
     else {need(r.status==='bounded','unknown physical outcome');live.push(id);}
   }
   need(same(live,expected),'missing continuation');
   for(const id of live){const branch=prefix.concat(mark+':'+id),path='continued/'+branch.slice(1).map(k=>k.replace(':','-')).join('_')+'.json',b=await io(path);
     need(same(b.prefix,branch)&&same(b.domain,G.nativeIds[b.required]),'new domain identity');queue.push({prefix:branch,mark:b.required,records:b.physical,expected:b.remaining});}
 }
 return {specimen:323,root,open:[],...totals};
}

export function leafChecker(G,perform) {
 const negative=G.bans[0].slice();for(const b of G.bans.slice(1))for(let i=0;i<b.length;i++)negative[i]|=b[i];
 return (g,hosts,record)=>{const tables=hosts.map(k=>g.bank.get(k)),baseDefects=g.D.slice();
   for(const cells of tables.slice(2))for(const [d,t]of cells){if(baseDefects[d]>=0&&baseDefects[d]!==t)throw Error('inconsistent signed premise');baseDefects[d]=baseDefects[g.opp[d]]=t;}
   return perform({G:g,bare:g.flags,positives:g.positives,primary:tables[0],secondary:tables[1],baseDefects,p1Outside:new Set(),negative},record);
 };
}

const [tree,w]=process.argv.slice(2);if(!/^[a-f0-9]{40}$/.test(tree)||!/^\d+$/.test(w))throw Error('usage: node verify-closed-world.mjs IMMUTABLE_COMMIT MARK19_ROW');
const root=execFileSync('git',['-C',dirname(fileURLToPath(import.meta.url)),'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim(),base='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/';
const txt=(p,c)=>execFileSync('git',['-C',root,'show',c+':'+p],{encoding:'utf8',maxBuffer:128*1024*1024});
function pinned(name,file,commit,size,sha){const s=txt(file,commit),at=s.indexOf('export function '+name+'('),z=s.slice(at,at+size);if(at<0||createHash('sha256').update(z).digest('hex')!==sha)throw Error('unverified helper '+name);return new Function(z.replace('export ','')+';return '+name)();}
const a=pinned('checkTerminal',base+'check-first-physical.mjs','158f590e79cef3e8d645caad68b4bbd1f5c43803',1469,'68cb8f894f7f79514de766d5221772b6b49991a2a351767a5578724bebf5612b');
const h=pinned('incompatible',base+'check-required-third.mjs','4ca003ded87869257ed90f5ba759f0d60e90fbc6',1219,'fca36a1cdd02ed5fde2ad4a1832d5671f8e5176d8e8fc305b4a61e7404d3ce5a');
const orig=pinned('verifyMarkedLeaf','research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fragment-intersection/verify-fragment-contradiction.mjs','e1b2b2d9472802c558c725faf333fbc1e3af7370',2996,'c0a560e0f0331be58ce09278253c3a9da2251c9327ff8dee2bf80a81971d5d2f');
const G=loadEnvironment(),io=(p,c=tree)=>JSON.parse(txt(base+p,c));console.log(JSON.stringify(await checkClosedWorld(G,io,Number(w),a,h,leafChecker(G,orig))));
