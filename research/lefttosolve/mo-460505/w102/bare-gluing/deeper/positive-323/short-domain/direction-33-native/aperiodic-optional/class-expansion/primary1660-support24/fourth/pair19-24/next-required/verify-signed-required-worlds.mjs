/* Check only immutable, already-recorded positive contradictions. Line closure
 * and its per-fragment equivalence calculation never read a different fragment.
 * We therefore compute the exact signs on the fragments named by each witness.
 * The separate complete native catalogue checker verifies every mandatory domain.
 * This replay requires no geometric witness search. */
import assert from 'node:assert/strict';
import { readFileSync, existsSync, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { prepareRoot, ops, verifyMarkedLeaf, sha } from '../../../verify.mjs';
import { inflateSync } from 'node:zlib';
import { createHash } from 'node:crypto';

const refs={
  "base": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/conditional-1575865-base.json",
    "c550e62c5e05b7313bbb5d07e21245df527e653a"
  ],
  "record": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/primary-136-signed-exclusions.json",
    "e5f0725639db727e1f6630fe5863edff1b8fa5e0"
  ],
  "old": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/canonical-73237.json",
    "4cd385ab4247ccf84e1a5aa31b4d7907821d7d59"
  ],
  "triangles": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/bare-2784-signed-clauses.json",
    "df114bf1ccd33c2764342ccd074f0e14779d742e"
  ],
  "p1": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-2784/canonical-209851.json",
    "6573927babf9ffe44952fb47853dd39b58935283"
  ],
  "edges": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json",
    "f53932c2d53f719fe488c0f0858f55c1ce59e0f7"
  ],
  "bankdata": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json",
    "29404cd6ed5e1e34980068ddb9c6af26f12ac82e"
  ],
  "domain": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fixed-host-quotient.json",
    "a6ee9d3fe929d630e71eb7b9293447805d47759f"
  ],
  "flags": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json",
    "a6ee9d3fe929d630e71eb7b9293447805d47759f"
  ],
  "p0": [
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-9735/canonical-320158.json",
    "2c8f2dee745a27fab480b96e4d31feda08aebe50"
  ]
};
const here=new URL('./',import.meta.url);
const read=p=>JSON.parse(readFileSync(p,'utf8'));
const file=process.argv[2]??fileURLToPath(new URL('additional-sixteen-required-worlds.json',here));
const packet=read(file);
const inputs=Object.fromEntries(Object.entries(refs).map(([key,[p]])=>[key,read(p)]));
const codec={decode:x=>Uint8Array.from(Buffer.from(x,'base64')),sha256:b=>createHash('sha256').update(b).digest('hex'),
  inflate:(x,size)=>{const b=inflateSync(Buffer.from(x,'base64'));if(b.length!==size)throw Error('size');return b;}};
const domain=verifyDomains(packet,inputs,codec);
const ids=new Set;
for(const group of packet.groups){for(const k of group.original_signed_hosts)ids.add(k);for(const k of group.signed_options)ids.add(group.required_support+':'+k);}
const lane=new URL('../../../',here),bare=new URL('../../../../../',lane);
const t=mkdtempSync(join(tmpdir(),'w102-signed33-physical-'));
try{
  if(!process.env.W102_NATIVE_59984){
    const bankDir=new URL('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/',bare);
    const bank=join(t,'rows.bin');
    execFileSync('python3',[fileURLToPath(new URL('decode-native-59984.py',bankDir)),fileURLToPath(new URL('native-59984-physical.json',bankDir)),bank]);
    process.env.W102_NATIVE_59984=bank;
  }
  const {g,flags,bank,negative}=prepareRoot([...ids].map(k=>k.split(':').map(Number)));
  const fromLane=p=>read(new URL(p,lane));
  const sources=[fromLane('complete.json').signed_inference.representatives,
    fromLane('third/first-26-complete.json').additional_orbits,fromLane('third/signed-after-26-638208.json').further_absolute,
    fromLane('bare-forest/conditional-d33-18.json').consequences.map(r=>r.remaining),
    fromLane('bare-forest/conditional-native-binaries.json').new_orbits.map(r=>r.forbidden)];
  for(const entries of sources)for(const [d,t]of entries)for(const a of [d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]]){
    const i=a*g.N+t;negative[i>>3]|=1<<(i&7);
  }
  assert.equal(sha(flags),'794bf483ceee6e7655a63f9201e4be6bfa748c64f5e450464b0c074092e61954');
  assert.equal(sha(negative),'fe33ed14f054ff325132db4837e4a1768179d9a9b0c343353beaaf5f0a32448c');
  const E={...g,flags,negative,m:new Map(bank.map(q=>[q.support+':'+q.id,q.cells])),
    f:{directPhysical:ops.direct,auditDirect:ops.audit,localLineFlags:ops.local,verifyMarkedLeaf},need:assert.ok};
  const physical=checkGeometry(E,packet);
  const later=new Set(packet.groups.map(g=>g.original_signed_hosts.join('/')));
  const unresolved=physical.unclassified.filter(v=>!later.has(v.join('/')));
  assert.equal(unresolved.length,0);
  console.log(JSON.stringify({domains:domain,physical,unresolved}));
}finally{rmSync(t,{recursive:true,force:true});}

export function verifyDomains(packet, inputs, codec) {
  const {base,record,old,triangles,p1,edges,bankdata,domain,flags}=inputs, N=2187;
  function must(x,m){if(!x)throw Error(m);}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function add(a,b){let n=0;for(let w=1;w<N;w*=3)n+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return n;}
  const neg=x=>add(x,x),rep=x=>Math.min(x,neg(x)),sub=(a,b)=>add(a,neg(b));
  // Physical directions are F3-valued vectors modulo multiplication by -1.
  function familyAxes(d,t){return [...new Set([d,rep(add(d,t)),rep(sub(d,t))])];}
  const key=(d,t)=>N*Math.min(...familyAxes(d,t))+t,canonical=c=>key(Math.floor(c/N),c%N);
  function ints(b){
    let i=0;
    function next(){let v=0;for(let j=0;j<6;j++){must(i<b.length,'end of data');const k=b[i++];v+=(k&127)*128**j;if(k<128)return v;}throw Error('oversized varint');}
    return {next,avail:()=>i<b.length};
  }
  function tables(p){
    const b=codec.inflate(p.grouped_zlib_base64,p.grouped_bytes),v=new DataView(b.buffer,b.byteOffset,b.byteLength);
    must(codec.sha256(b)===p.grouped_sha256,'native table hash');
    const out=new Map();let at=0;
    for(let s=0;s<36;s++){
      must(b[at++]===s,'support order');const groups=v.getUint16(at,true);at+=2;
      for(let j=0;j<groups;j++){
        const dirs=[];for(let i=0;i<13;i++){dirs.push(v.getUint16(at,true));at+=2;}
        const count=v.getUint16(at,true);at+=2;
        for(let i=0;i<count;i++){
          const id=v.getUint16(at,true);at+=2;const vals=[0];
          for(let r=0;r<3;r++){const c=b[at++];vals.push(c&16?neg(dirs[c&15]):dirs[c&15]);}
          const bits=v.getUint32(at,true);at+=4;
          out.set(s+':'+id,dirs.map((d,l)=>[d,vals[(bits>>>(2*l))&3]]));
        }
      }
    }
    must(at===b.length&&out.size===59984,'complete native universe');return out;
  }
  const bank=tables(bankdata);
  const outputs=[];
  for(const group of packet.groups){
  const h={fixed:[group.original_signed_hosts[0],group.original_signed_hosts[2],group.original_signed_hosts[1],...group.original_signed_hosts.slice(3)], required_support:group.required_support, rejected:group.rejections.map(([id,index])=>[group.required_support+':'+id,packet.proof_dictionary[index]])};
  const fixed=h.fixed.map(k=>bank.get(k));
  must(h.fixed[0]==='7:1351'&&h.fixed[1].startsWith('19:')&&h.fixed[2].startsWith('24:')&&Number.isInteger(h.required_support)&&h.required_support>=0&&h.required_support<36,'scope');
  const bm=codec.decode(base.raw_base64);
  must(codec.sha256(bm)===record.initial_sha256,'baseline signed mask');
  for(const c of [...record.first_group.map(q=>q.d*N+q.t),...record.additional_orbits])for(const d of familyAxes(Math.floor(c/N),c%N)){
    const k=d*N+c%N;bm[k>>3]|=1<<(k&7);
  }
  must(codec.sha256(bm)===record.result.sha256,'conditional signed mask');
  const known=new Map([[1,0]]),cat=domain.catalogue;
  for(const tri of cat.specification){
    const pts=tri.map((r,j)=>3*cat.rows[r].reduce((v,d)=>3*v+d,0)+(cat.phases[r]+Number(j===2))%3);
    const t=pts.reduce(add,0);
    for(const x of pts)for(const y of pts)if(x!==y)known.set(rep(sub(x,y)),t);
  }
  must(known.size===109,'original signed geometry');
  const original=new Set([...known].map(p=>key(...p)));
  const req=new Map();for(const [k,p]of h.rejected)if(p.reason==='clause')req.set(p.source+':'+p.ordinal,p.lits);
  const b0=ints(codec.decode(old.packed_base64)),dict=[];let prev=[];
  for(let n=b0.next(),v=0;n-->0;){v+=b0.next();dict.push(v);}
  function testSource(s,i,row){const ref=req.get(s+':'+i);if(ref){must(same(ref,row),'clause ordinal');req.delete(s+':'+i);}}
  for(let i=0;i<old.clauses;i++){
    const prefix=b0.next(), suffix=b0.next(),r=prev.slice(0,prefix);let v=r.at(-1)??0;
    for(let s=0;s<suffix;s++){v+=b0.next();r.push(v);}
    testSource(0,i,r.map(k=>dict[k]));prev=r;
  }
  const tbytes=codec.decode(triangles.packed_base64);must(codec.sha256(tbytes)===triangles.packed_sha256,'physical archive');
  const b2=ints(tbytes);const seq=()=>Array.from({length:b2.next()},()=>b2.next());
  const n2=b2.next();for(let i=0;i<n2;i++){
    const r=seq();testSource(2,i,r);b2.next();for(let j=2*b2.next();j-->0;)b2.next();
    b2.next();b2.next();seq();seq();for(let j=5*b2.next();j-->0;)b2.next();
  }
  if([...req.keys()].some(k=>k.startsWith('4:'))){
    const b4=ints(codec.decode(inputs.p0.packed_base64)),raw=new Uint8Array(inputs.p0.count*8);
    const view=new DataView(raw.buffer);let a=0,i=0;
    while(b4.avail()){
      a+=b4.next();let b=0, n=b4.next();must(n>0,'byte group');
      while(n-->0){b+=b4.next();testSource(4,i,[a,b]);view.setUint32(i*8,a,true);view.setUint32(i*8+4,b,true);i++;}
    }
    must(i===320158&&codec.sha256(raw)===inputs.p0.raw_le_u32_pairs_sha256,'first paired roster');
  }
  const b5=ints(codec.decode(p1.leb128_base64));let a=0,b=0,i=0;const flat=new Uint8Array(8*p1.rows),vw=new DataView(flat.buffer);
  while(b5.avail()){
    const d=b5.next();a+=d;b=(d?0:b)+b5.next();testSource(5,i,[a,b]);vw.setUint32(8*i,a,true);vw.setUint32(8*i+4,b,true);i++;
  }
  must(req.size===0&&!b0.avail()&&!b2.avail()&&i===209851&&codec.sha256(flat)===p1.raw_pair_sha256,'physical source coverage');
  const horns=edges.edges.flatMap(([a,bs])=>bs.map(b=>[canonical(a),canonical(b)])),seen=new Set();
  for(const [row,p]of h.rejected){
    must(row.startsWith(h.required_support+':')&&bank.has(row)&&!seen.has(row),'native candidate');seen.add(row);
    const table=bank.get(row),facts=new Set(original);
    for(const t of [...fixed,table])for(const [d,v]of t)facts.add(key(d,v));
    for(const i of p.inferred??[]){const [x,y]=horns[i];must(facts.has(x),'missing antecedent');facts.add(y);}
    const incidence=new Map();for(const c of facts)for(const axis of familyAxes(Math.floor(c/N),c%N))incidence.set(axis,c%N);
    if(p.reason==='negative')must(facts.has(p.c)&&!!(bm[p.c>>3]&(1<<(p.c&7))),'negative cell');
    else if(p.reason==='common_nonshort'){
      const f=bank.get(p.source),v=new Map(table),w=new Map(f);
      must(h.fixed.includes(p.source)&&v.has(p.axis)&&w.has(p.axis)&&(v.get(p.axis)!==0||w.get(p.axis)!==0)&&
        !same(table,f),'distinct vector planes through a long direction');
    }else if(p.reason==='signed_clash'){
      must(p.totals.length===2 && p.totals[0]!==p.totals[1] && p.totals.every(t=>
        [...facts].some(c=>c%N===t && familyAxes(Math.floor(c/N),t).includes(p.d))),'opposite signed requirements');
    }else if(p.reason==='vector_intersection'){
      const prior=bank.get(p.source),a=new Map(table),b=new Map(prior);
      must(h.fixed.includes(p.source) && p.axes.length===2 && p.axes[0]!==p.axes[1] &&
        p.axes.every(d=>a.has(d)&&b.has(d)) && !same(table,prior),'two vector planes share a rank-two space');
    }else if(p.reason==='short_cap'){
      const [a,b,c]=p.axes;must(new Set(p.axes).size===3&&p.axes.every(v=>incidence.get(v)===0)&&
        [rep(add(a,b)),rep(sub(a,b))].includes(c),'collinear triple of short directions');
    }else if(p.reason==='clause')must(p.lits.every(x=>facts.has(x)),'forbidden signed clause');
    else throw Error('unsupported proof kind');
  }
  const s29=[...bank.keys()].filter(k=>k.startsWith(h.required_support+':'));
  const actual=s29.filter(k=>!seen.has(k)).map(k=>Number(k.split(':')[1])).sort((a,b)=>a-b);
  must(same(actual,[...group.signed_options].sort((a,b)=>a-b))&&s29.length===group.universe,'incomplete compulsory support');
  outputs.push({world:group.world,required_support:h.required_support,raw:s29.length,signed:actual.length});
  }
  return outputs;
}


function checkGeometry(E, packet) {
  const {N, F, flags, rep, opp, sub, add, D, negative, m, f} = E;
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const count = {direct:0, intersections:0, direct_joins:0, subsequent_joins:0, forced_lines:0, unclassified:[]};
  for (const group of packet.groups) {
    const signedOptions = new Set(group.signed_options.map(id => group.required_support + ':' + id));
    const covered = new Set();
    const prefix = group.original_signed_hosts;
    for (const result of group.direct) {
      assert.ok(signedOptions.has(result.k) && !covered.has(result.k));
      covered.add(result.k);
      const hosts = [prefix[0],prefix[2],prefix[1],...prefix.slice(3),result.k].map(k => m.get(k));
      const physical = result.proof.fragment;
      assert.ok(Number.isInteger(physical) && physical >= 0 && physical < F);
      const local = flags.subarray(physical*N,(physical+1)*N);
      const g = {N,F:1,rep,opp,sub,add,D};
      const n = f.auditDirect(g,local,hosts,{...result.proof,fragment:0});
      assert.equal(n,result.n);
      count.direct++; count.direct_joins += n;
    }
    for (const row of group.signed_intersections) {
      const last = row.keys.at(-1);
      assert.ok(signedOptions.has(last) && !covered.has(last) && same(row.keys.slice(0,-1),prefix));
      covered.add(last);
      if (row.proof.status === 'bounded') { count.unclassified.push(row.keys); continue; }
      const ids = [];
      const index = physical => {
        assert.ok(Number.isInteger(physical) && physical >= 0 && physical < F);
        if (!ids.includes(physical)) ids.push(physical);
        return ids.indexOf(physical);
      };
      const trace = row.proof.trace.map(original => {
        const step = [...original]; step[1] = index(step[1]);
        if (step[0].startsWith('cross_')) {
          step[2] = index(step[2]);
          if (step[0] === 'cross_physical') step[9] = index(step[9]);
        }
        return step;
      });
      const g = {N,F:ids.length,rep,opp,sub,add,D};
      const root = new Uint8Array(N*ids.length);
      ids.forEach((physical,i)=>root.set(flags.subarray(N*physical,N*(physical+1)),i*N));
      const hosts = [prefix[0],prefix[2],prefix[1],...prefix.slice(3),last].map(k=>m.get(k));
      const direct = f.directPhysical(g,root,hosts);
      assert.equal(direct.status,'bounded');
      const current = f.localLineFlags(g,root,hosts,direct.strengthened).flags;
      const positives = ids.map((_,i)=>{
        const members=[];for(let x=0;x<N;x++)if(current[i*N+x]===1)members.push(x);
        return members;
      });
      const table=D.slice();
      for(const host of hosts.slice(2))for(const [d,t] of host) {
        assert.ok(table[d]<0 || table[d]===t);
        table[d]=table[opp[d]]=t;
      }
      const env={G:g,bare:current,positives,primary:hosts[0],secondary:hosts[1],
        baseDefects:table,p1Outside:new Set(),negative};
      const result=f.verifyMarkedLeaf(env,{...row.proof,trace});
      assert.ok(same(result,row.checked));
      count.intersections++;count.subsequent_joins+=result.joins;count.forced_lines+=result.extra_inferred_lines;
    }
    assert.equal(covered.size,signedOptions.size);
  }
  return count;
}
