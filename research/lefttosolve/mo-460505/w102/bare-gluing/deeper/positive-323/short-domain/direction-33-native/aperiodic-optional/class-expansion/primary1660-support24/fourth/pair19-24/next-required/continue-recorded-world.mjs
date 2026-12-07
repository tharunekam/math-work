// Continue a recorded W102 native-19 world one complete required mark at a time.
// node continue-recorded-world.mjs WORLD OUTPUT_DIRECTORY MAX_NEW_NODES
import assert from 'node:assert/strict';
import { existsSync, linkSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { inflateSync } from 'node:zlib';
import { extendPhysical, makeEnvironment, ops, prepareRoot, sha, solveMarkedIntersection, verifyMarkedLeaf }
  from '../../../verify.mjs';

const world=Number(process.argv[2]), output=process.argv[3], budget=Number(process.argv[4]);
const released=[102,108,122,167,169,172,95,123,164,185,103,107,158,146,149,161,180,110,147,163,162,181,198,125,148,176,109,193,187,192,186];
const control=process.argv[5]==='--check-known-183';
assert.ok(output && Number.isInteger(budget) && budget>0 && budget<=50);
assert.ok(released.includes(world) || (control && world===183 && budget===1));
const oldMark={"55":3,"111":0,"112":27,"187":21,"188":21,"245":21,"303":21,"304":21,"329":3,"330":3,"331":21,"332":3,"336":3,"357":3,"358":3,"359":3,"360":3,"373":3,"374":0,"375":0,"376":3,"399":3,"400":3,"401":3,"402":3,"403":5,"404":5,"417":21,"557":5,"606":21,"608":21,"615":21,"616":21,"646":21,"648":21,"676":21,"701":27,"702":27,"704":5,"823":3,"824":0,"1003":3,"1027":3,"1095":21,"1096":21,"1188":3,"1193":21,"1195":21,"1233":21,"1235":21,"1263":3,"1378":21,"1401":3,"1403":3,"1649":21,"1654":5,"1780":0,"1787":21,"1788":21,"1825":29,"1827":29,"1877":3,"1879":5,"1893":3,"1894":3,"2077":21,"2287":3,"2299":0,"2300":0,"2373":5,"2375":3,"2401":27,"2403":27,"2571":21,"2572":21,"2625":21,"2627":21,"2637":21,"2638":21,"2664":3,"2669":21,"2670":21,"2671":21,"2672":21,"2781":3,"2785":3,"2787":3,"2849":0,"2850":0,"2853":3,"2854":3,"2877":21,"2879":21,"2946":3,"2948":29,"3063":5,"3064":0,"3125":3,"3161":21,"3341":29,"3342":29,"3351":0,"3353":3,"3355":3,"3369":21,"3553":21,"3568":21,"3683":21,"3717":3,"3776":21,"3978":3,"4047":21,"4048":21,"4140":3,"4146":21,"4285":3,"4325":21,"4353":21,"4355":21};
const pairDir=new URL('../',import.meta.url), lane=new URL('../../../',import.meta.url);
const bareDir=new URL('../../../../../',lane), basis=new URL('short-domain/',bareDir);
const read=(dir,name)=>JSON.parse(readFileSync(new URL(name,dir),'utf8'));
const root=read(pairDir,'plane-world-'+world+'.json');
assert.equal(root.world,world);
assert.deepEqual(root.condition,[1297,33]);
const direct=Array.from({length:13},(_,n)=>read(pairDir,'direct-'+String(100*n).padStart(4,'0')+'.json'))
  .flatMap(s=>s.records).filter(r=>r.world===world&&r.record.status==='no_direct_contradiction');
assert.deepEqual(root.results.map(r=>r.keys),direct.map(r=>r.keys));
const openRoot=root.results.filter(r=>r.physical.status==='bounded' && r.intersection.status==='bounded');
assert.deepEqual(root.open,openRoot.map(r=>r.keys[1]));
const anchorDigest=sha(Buffer.from(JSON.stringify(root)));
mkdirSync(output,{recursive:true});
const temporary=mkdtempSync(join(tmpdir(),'w102-next-native-'));
try {
  if(!process.env.W102_NATIVE_59984) {
    const origin=new URL('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/',bareDir);
    const db=join(temporary,'rows.bin');
    execFileSync('python3',[fileURLToPath(new URL('decode-native-59984.py',origin)),
      fileURLToPath(new URL('native-59984-physical.json',origin)),db]);
    process.env.W102_NATIVE_59984=db;
  }
  const raw=readFileSync(process.env.W102_NATIVE_59984);
  assert.equal(sha(raw),'1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5');
  const needed=[...new Set(root.results.flatMap(r=>r.keys))].map(k=>k.split(':').map(Number));
  const {g,flags,primary,negative}=prepareRoot(needed);
  const early=Uint8Array.from(negative);
  assert.equal(sha(early),'c1e233cdc07e82f256bae02d5ad957a063631b0693a0a33d0cebfc3fa016decb');
  const deltas=[read(lane,'complete.json').signed_inference.representatives,
    read(lane,'third/first-26-complete.json').additional_orbits,
    read(lane,'third/signed-after-26-638208.json').further_absolute,
    read(lane,'bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),
    read(lane,'bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)];
  for(const ds of deltas)for(const [d,t] of ds)for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]) {
    const i=a*g.N+t;negative[i>>3]|=1<<(i&7);
  }
  assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
  const original=new Uint8Array(g.F*g.N);
  for(const start of [0,1150,2300,3450]){
    const m=read(basis,'bare-physical-flags-'+start+'.json');
    const b=inflateSync(Buffer.from(m.flags_zlib_base64,'base64'));
    assert.equal(sha(b),m.sha256);original.set(b,start*g.N);
  }
  assert.equal(sha(original),'ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0');
  const seeds=Array.from({length:g.F},()=>[]);
  for(let i=0;i<original.length;i++)if(original[i]===1)seeds[Math.floor(i/g.N)].push(i%g.N);
  const bank=new Map, byMark=Array.from({length:36},()=>[]);
  for(let offset=0;offset<raw.length;offset+=55) {
    const mark=raw[offset],id=raw.readUInt16LE(offset+1),key=mark+':'+id;
    const cells=Array.from({length:13},(_,i)=>[raw.readUInt16LE(offset+3+4*i),raw.readUInt16LE(offset+5+4*i)]);
    const H={mark,id,key,cells,table:new Map(cells),short:cells.filter(a=>!a[1]).map(a=>a[0])};
    assert.ok(!bank.has(key));bank.set(key,H);
    if(cells.every(([d,t])=>{const i=d*g.N+t;return !(early[i>>3]&(1<<(i&7)))}))byMark[mark].push(H);
  }
  assert.equal(bank.size,59984);
  function valid(H,fixed) {
    for(const A of fixed){
      const common=H.cells.filter(([d])=>A.table.has(d));
      if(common.some(([d,t])=>A.table.get(d)!==t))return false;
      if(common.length>0&&common.length<13&&(common.length!==1||common[0][1]!==0))return false;
    }
    const shorts=new Set([...fixed,H].flatMap(r=>r.short)), xs=[...shorts];
    for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++) {
      if(shorts.has(g.rep[g.add(xs[i],xs[j])])||shorts.has(g.rep[g.sub(xs[i],xs[j])]))return false;
    }
    return true;
  }
  function bareJoin(tables) {
    const D=g.D.slice();
    for(const T of tables)for(const[d,t] of T){assert.ok(D[d]<0||D[d]===t);D[d]=D[g.opp[d]]=t;}
    for(let f=0;f<seeds.length;f++){
      const inside=seeds[f].slice(),seen=new Set(inside),prev=new Map;
      for(let i=1;i<inside.length;i++)for(let j=0;j<i;j++){
        const x=inside[j],y=inside[i],d=g.rep[g.sub(x,y)],t=D[d];
        if(t<0)continue;
        const z=g.sub(t,g.add(x,y));if(seen.has(z))continue;
        seen.add(z);inside.push(z);prev.set(z,[x,y,d,t,z]);
        const exterior=original[f*g.N+z]===2;
        if(!exterior&&inside.length<28)continue;
        const terminal=exterior?[z]:inside.slice(),used=new Set,leaves=[],trace=[];
        function back(v){if(used.has(v))return;used.add(v);const q=prev.get(v);if(!q){leaves.push(v);return;}
          back(q[0]);back(q[1]);trace.push(q);}
        terminal.forEach(back);
        return {reason:exterior?'exterior':'capacity',fragment:f,terminal,leaves,trace};
      }
    }
    return null;
  }
  const queue=openRoot.map(r=>r.keys), frozenScopes=[], started=Date.now();
  let newNodes=0, examined=0;
  while(queue.length) {
    const keys=queue.shift();
    assert.equal(keys[0],'7:1351');
    const fixed=keys.map(k=>{assert.ok(bank.has(k));return bank.get(k)});
    const name='world-'+world+'-'+keys.map(s=>s.replace(':','_')).join('-')+'.json';
    const target=join(output,name), contract='signed33-required-native-v1';
    let body;
    if(existsSync(target)){
      const env=JSON.parse(readFileSync(target,'utf8'));body=env.result;
      assert.equal(env.sha256,sha(Buffer.from(JSON.stringify(body))));
      assert.equal(body.contract,contract);assert.equal(body.anchor_sha256,anchorDigest);
      assert.equal(body.world,world);assert.deepEqual(body.keys,keys);
      const frozenSupport=body.mandatory_support;
      assert.ok(Number.isInteger(frozenSupport) && frozenSupport>=0 && frozenSupport<36);
      assert.ok(!fixed.some(h=>h.mark===frozenSupport) && oldMark[fixed[1].id]!==frozenSupport);
      const rebuilt=byMark[frozenSupport].filter(h=>valid(h,fixed)).sort((a,b)=>a.id-b.id).map(h=>h.key);
      assert.deepEqual(body.rows.map(r=>r.key),rebuilt);
      const pending=[];
      for(const row of body.rows){
        if(row.direct){assert.ok(['exterior','capacity'].includes(row.direct.reason));continue;}
        if(row.physical.status==='join_contradiction')continue;
        assert.equal(row.physical.status,'bounded');
        if(row.intersection.status==='bounded')pending.push(row.key);
        else {assert.equal(row.intersection.status,'excluded');assert.ok(row.receipt?.terminal);}
      }
      assert.deepEqual(body.open,pending);
    }else {
      if(newNodes>=budget||Date.now()-started>35*60*1000){queue.unshift(keys);break;}
      const forbidden=new Set([...fixed.map(h=>h.mark),oldMark[fixed[1].id]]);
      assert.ok(Number.isInteger(oldMark[fixed[1].id]));
      let options,selection;
      for(let m=0;m<36;m++)if(!forbidden.has(m)){
        const compatible=byMark[m].filter(h=>valid(h,fixed));
        if(options===undefined||compatible.length<options.length){options=compatible;selection=m;}
      }
      if(options===undefined){frozenScopes.push(keys);continue;}
      const second=fixed[2].cells, extra=[fixed[1].cells,...fixed.slice(3).map(h=>h.cells)];
      let state=extendPhysical(g,flags,[primary,second],ops);
      assert.ok(state.flags);
      const current=[primary,second];
      for(const t of extra){current.push(t);state=extendPhysical(g,state.flags,current,ops);assert.ok(state.flags);}
      const rows=[],open=[];
      for(const option of options.sort((a,b)=>a.id-b.id)){
        const all=[...current,option.cells],plain=bareJoin(all);
        if(plain){rows.push({key:option.key,direct:plain});continue;}
        const next=extendPhysical(g,state.flags,all,ops);
        const r={key:option.key,physical:next.certificate};
        if(next.flags){
          const env=makeEnvironment(g,next.flags,primary,second,[...extra,option.cells],negative);
          r.intersection=solveMarkedIntersection(env,0,0);
          if(r.intersection.status==='excluded')r.receipt=verifyMarkedLeaf(env,r.intersection);
          else{assert.equal(r.intersection.status,'bounded');open.push(option.key);}
        }
        rows.push(r);
      }
      body={contract,world,anchor_sha256:anchorDigest,keys,mandatory_support:selection,rows,open};
      const env={result:body,sha256:sha(Buffer.from(JSON.stringify(body)))};
      const tmp=join(output,'.'+name+'.'+process.pid+'.tmp');
      writeFileSync(tmp,JSON.stringify(env)+'\n',{flag:'wx'});
      try{linkSync(tmp,target);}catch(e){
        if(e.code!=='EEXIST'||readFileSync(tmp,'utf8')!==readFileSync(target,'utf8'))throw e;
      }finally{rmSync(tmp,{force:true});}
      newNodes++;examined+=rows.length;
    }
    assert.ok(Array.isArray(body.open)&&Array.isArray(body.rows));
    for(const k of body.open)queue.push([...keys,k]);
  }
  console.log(JSON.stringify({world,new_nodes:newNodes,new_signed_native_alternatives:examined,
    unprocessed:queue.length,complete_choices_on_considered_marks:frozenScopes,
    exhausted:queue.length===0&&frozenScopes.length===0}));
} finally { rmSync(temporary,{recursive:true,force:true}); }
