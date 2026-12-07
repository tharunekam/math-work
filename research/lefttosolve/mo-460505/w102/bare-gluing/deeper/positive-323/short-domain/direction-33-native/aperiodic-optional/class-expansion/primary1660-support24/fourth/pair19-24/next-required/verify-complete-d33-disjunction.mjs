import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync,readFileSync,rmSync,writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname,join } from 'node:path';
import { fileURLToPath,pathToFileURL } from 'node:url';

export async function verifyDisjunction(loadFile, P, tree, geometry) {
  const demand = (ok, why) => { if (!ok) throw Error(why); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const asSet = a => new Set(a);
  const key = (p,w,r) => [p,w,r].join(':');
  const setEqual = (a,b) => a.size === b.size && [...a].every(x=>b.has(x));
  const indexPin='bfad54f72e165b9f6dc8828e4a05e3bcfe9819b1';
  const index=(await loadFile(P+'original-291-disjunction-index.json',indexPin)).data;
  const plan=(await loadFile(P+'plan-455-next-native-supports.json',index.plan)).data;
  const ref=name=>loadFile(...index.sources[name]).then(x=>x.data);
  const Z=P.split('/short-domain/')[0]+'/short-domain/';
  const alternatives=(await loadFile(Z+'vector-1297-rare-models.json',index.initial_signed_disjunction.primary_alternatives_source)).data.filter(x=>x.t===33);
  demand(same(alternatives.map(x=>x.template).sort(),[1660,1664]),'primary alternatives');
  for (const a of alternatives) demand(same(a.table.filter(v=>v[1]===33).map(v=>v[0]).sort((a,b)=>a-b),[1297,1330,1354]),'signed aliases');
  const identifiers = new Map(index.exact_indexed_domains.map(r=>[key(r.primary,r.case_index,r.row),r]));
  demand(identifiers.size===291,'repeated primary and native choice');
  const original=new Set();
  for (const p of [1660,1664]) {
    const a=await ref('native'+p);
    demand(a.signed_tables_checked===13068 && a.cases.length === a.primitive_eligible,'raw native coverage');
    for (const [w,c] of a.cases.entries()) {
      if(c.outcome!=='retained')continue;
      demand(c.unconditioned_row[0]===19,'wrong marked native plane');
      original.add(key(p,w,c.unconditioned_row[1]));
    }
    demand(a.retained===(p===1660?170:121),'initial physical domain totals');
  }
  demand(setEqual(original,new Set(identifiers.keys())),'original row identities differ');
  let live=original, previous=null, historicGone=0;
  const drop=(remaining,stamp)=>{
     demand([...remaining].every(id=>live.has(id)),'non-nested domain at '+stamp);
     for (const id of live) if(!remaining.has(id)) demand(identifiers.get(id).status===stamp,'incorrect source attribution '+id);
     live=remaining;
  };
  for (const rec of index.historical_nested_certificates) {
    const path=index.sources.base231[0].replace('remaining-after-231.json',rec.file);
    const data=(await loadFile(path,rec.commit)).data;
    const frontier=data.primary_models||data.remaining;
    const all=frontier.flatMap(e=>(e.unclassified||e.unclassified_case_index_and_row).map(([w,r])=>key(e.primary,w,r)));
    const next=asSet(all);
    demand(all.length===next.size && next.size===rec.remaining && live.size-next.size===rec.eliminated,'historical identity count');
    if(previous && data.previous) demand(data.previous===previous,'snapshot predecessor');
    drop(next,rec.commit);previous=rec.commit;historicGone+=rec.eliminated;
  }
  demand(historicGone===231 && live.size===60,'historical coverage');
  const direct=await ref('direct'),manifest=await ref('local28');
  demand(direct.original_disjunction===291&&JSON.parse(direct.stdout).checked===1201,'direct projected domain');
  for(const [kind,dropWorlds] of [['direct',direct.additional_closed_native_support19.map(r=>r.world)],['local28',manifest.excluded_here],['old95',[95]],['old108',[108]]]) {
    if(kind==='old95'||kind==='old108') demand((await ref(kind)).world===dropWorlds[0],'earlier finished world');
    const ids=asSet(dropWorlds);const next=asSet([...live].filter(id=>!ids.has(identifiers.get(id).case_index)));
    demand(live.size-next.size===ids.size,'earlier complete splits overlap');drop(next,index.sources[kind][1]);
  }
  demand(live.size===29 && [...live].every(k=>identifiers.get(k).primary===1660 && identifiers.get(k).status==='advanced-to-29'),'terminal signed domains');
  const expectedWorlds=asSet([...live].map(k=>identifiers.get(k).case_index));
  demand(setEqual(expectedWorlds,asSet(Object.keys(plan.worlds).map(Number))),'native 24 plan wrong world');
  const rawPairs=new Set(), earlierPairs=new Set(), sources={}; let nraw=0,rawLive=0;
  for(const [start,pin] of direct.blocks){
    const name=index.sources.direct[0].replace('complete-direct.json','direct-'+String(start).padStart(4,'0')+'.json');
    const block=(await loadFile(name,pin)).data;demand(block.start===nraw && block.records.length===block.end-block.start,'raw pair partition');nraw=block.end;
    for(const r of block.records) if(r.record.status==='no_direct_contradiction'){
      rawLive++;if(expectedWorlds.has(r.world)){const k=r.world+'|'+r.keys.join('/');demand(!rawPairs.has(k),'duplicate raw pair');rawPairs.add(k);}
    }
  }
  demand(nraw===1201&&rawLive===718&&rawPairs.size===467,'complete earlier projected pair space');
  for(const e of index.earlier_twelve_pair_exclusions){
    const p=e.proof,head=e.world+'|'+e.keys.join('/');
    if(!sources[p]){
      const file=({'26396a102f853cc5a83e00a5c64c0821916ea151':'additional-sixteen-required-worlds.json','b00d51b8ea74b2535ec1ed226305073a51ca978a':'world-107-native29-forced.json','e81ed8242c1d1c693ba01e4d68d284dd91e6245e':'hosted-31-static-reduction.json'})[p];
      demand(file,'unidentified early pair proof');sources[p]=(await loadFile(P+file,p)).data;
    }
    const d=sources[p];let valid=false;
    if(d.groups){
      const links=new Map(d.groups.map(g=>[g.original_signed_hosts.join('/'),g.after_intersections.map(k=>g.original_signed_hosts.concat(k).join('/'))]));
      const pending=[e.keys.join('/')],seen=new Set();valid=true;
      for(let i=0;i<pending.length;i++){const k=pending[i];if(seen.has(k)||!links.has(k)){valid=false;break;}seen.add(k);pending.push(...links.get(k));}
    }else if(d.fixed_pair) valid=d.world===e.world && same(d.fixed_pair,[['native-19',+e.keys[2].split(':')[1]],['native-24',+e.keys[1].split(':')[1]]]) && !!d.forced_host_contradiction;
    else valid=d.results.some(r=>r.world===e.world&&same(r.keys,e.keys)&&r.bad.length>0);
    demand(valid && rawPairs.has(head) && !earlierPairs.has(head),'unproved earlier removed pair');earlierPairs.add(head);
  }
  const planned=new Set(Object.entries(plan.worlds).flatMap(([w,rs])=>rs.map(r=>w+'|'+r.keys.join('/'))));
  demand(setEqual(new Set([...rawPairs].filter(k=>!earlierPairs.has(k))),planned),'plan omitted an initially feasible signed pair');
  const totals={worlds:0,root_pairs:0,nodes:0,original_native_rows:0,signed_rows:0,fully_replayed_packets:0};
  const proofs=[];
  for(const w of [...expectedWorlds].sort((a,b)=>a-b)){
    const source=await loadFile(P+'world-'+w+'-complete.json',tree),d=source.data;
    demand(d.world===w && d.specimen===323 && same(d.assumption,[1297,33]) && d.plan===index.plan,'world provenance');
    const expected=plan.worlds[w],nodes=new Map();
    const ingest=async packet=>{
      demand(packet.world===w,'mismatched packet');
      if(geometry){await geometry(packet);totals.fully_replayed_packets++;}
      for(const g of packet.groups){
        const root=g.original_signed_hosts,id=root.join('/');
        demand(!nodes.has(id) && root.every(k=>Number(k.split(':')[0])!==g.required_support),'repeated node or native mark');
        for(const v of g.after_intersections) demand(Number(v.split(':')[0])===g.required_support,'unexpected child support');
        demand(new Set(g.after_intersections).size===g.after_intersections.length && g.signed_options.length+g.rejections.length===g.universe,'incomplete structural split');
        nodes.set(id,{mark:g.required_support,kids:g.after_intersections.map(k=>id+'/'+k)});
        totals.original_native_rows+=g.universe;totals.signed_rows+=g.signed_options.length;
      }
    };
    if (d.groups) await ingest(d);
    else {
      demand(d.verified_blocks?.length && d.unresolved.length===0,'missing block manifest');
      for(const block of d.verified_blocks){
        const b=await loadFile(P+block.path,block.commit);
        demand(b.blob===block.blob&&b.data.world===w,'verified block reference');
        for(const f of b.data.files){
          const raw=await loadFile(P+f.path,block.commit);
          demand(raw.blob===f.blob,'source packet bytes');
          await ingest(raw.data);
        }
      }
    }
    const roots=expected.map(r=>r.keys.join('/'));
    const row=[...live].map(k=>identifiers.get(k)).find(r=>r.case_index===w);
    demand(row.native24_choices===roots.length && d.native_id==='19:'+row.row,'native mark identity');
    demand(roots.every((k,i)=>nodes.get(k)?.mark===expected[i].required_support),'missing initial native split');
    const seen=new Set(),todo=roots.slice();
    for(let i=0;i<todo.length;i++){
      const id=todo[i],node=nodes.get(id);demand(node&&!seen.has(id),'open or repeated signed alternative '+id);
      seen.add(id);todo.push(...node.kids);
    }
    demand(seen.size===nodes.size,'unreachable proof node');
    totals.nodes+=nodes.size;totals.root_pairs+=roots.length;totals.worlds++;
    proofs.push({world:w,native19:row.row,native24:expected.map(g=>Number(g.keys[1].split(':')[1])),nodes:nodes.size,blob:source.blob});
  }
  demand(totals.worlds===29&&totals.root_pairs===455,'final pair coverage');
  demand(index.earlier_twelve_pair_exclusions.length===12 && index.individually_audited_original_remaining_pair_candidates===467,'earlier pair stage');
  return {original_cases:291,earlier_finished:262,early_pair_exclusions:12,physical_aliases:[1297,1330,1354],totals,proofs,open:[]};
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const here=dirname(fileURLToPath(import.meta.url));
  const root=execFileSync('git',['-C',here,'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim();
  const base=here.slice(root.length+1)+'/';
  const tree='df83e4acba6328e68b3f2d771c13d2367e4b107f';
  async function loadFile(path,ref) {
    if(!/^[0-9a-f]{40}$/.test(ref)||!path.startsWith('research/lefttosolve/mo-460505/w102/')||path.includes('..')) throw Error('unsafe source reference');
    const bytes=execFileSync('git',['-C',root,'show',ref+':'+path],{maxBuffer:128*1024*1024});
    const blob=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
    return {blob,data:JSON.parse(bytes)};
  }
  const all=process.argv.slice(2);
  if(all.some(x=>x!=='--geometry')||all.length>1) throw Error('usage: node verify-complete-d33-disjunction.mjs [--geometry]');
  const tmp=mkdtempSync(join(tmpdir(),'w102-d33-291-'));
  try {
    const replay=all.includes('--geometry')?async packet=>{
      const file=join(tmp,'proof.json');writeFileSync(file,JSON.stringify(packet));
      execFileSync(process.execPath,[join(here,'verify-signed-required-worlds.mjs'),file],{cwd:root,stdio:['ignore','inherit','inherit']});
    }:null;
    const result=await verifyDisjunction(loadFile,base,tree,replay);
    console.log(JSON.stringify(result));
  } finally {rmSync(tmp,{force:true,recursive:true});}
}
