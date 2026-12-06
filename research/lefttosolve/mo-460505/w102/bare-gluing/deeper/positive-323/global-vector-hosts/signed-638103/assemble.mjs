import {readFileSync,writeFileSync,readdirSync,mkdtempSync,rmSync} from 'node:fs';
import {dirname,join,resolve} from 'node:path';
import {tmpdir} from 'node:os';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {inflateSync,deflateSync} from 'node:zlib';
import {loadInputs} from '../../nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/verify.mjs';
const here=dirname(fileURLToPath(import.meta.url)),out=process.argv[2];
if(!out)throw Error('Expected output JSON filename');
const get=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex');
const req=(v,m)=>{if(!v)throw Error(m);};
const request=get(join(here,'requests','first-638103.json')),old=Buffer.alloc(597872),now=Buffer.alloc(597872),stats={},receipts=[];
const oldDir=resolve(here,'../coset-ranges');
for(const n of readdirSync(oldDir).filter(x=>/^r\d{6}-\d{6}\.json$/.test(x)).sort()){
 const q=get(join(oldDir,n)),bits=inflateSync(Buffer.from(q.bitmask_zlib_base64,'base64'));
 req(bits.length===old.length&&sha(bits)===q.bitmask_sha256,'historic mask checksum');
 for(let i=0;i<bits.length;i++)old[i]|=bits[i];
}
for(let lo=0;lo<925771;lo+=25000){
 const hi=Math.min(925771,lo+25000),name='r'+String(lo).padStart(6,'0')+'-'+String(hi).padStart(6,'0')+'.json',
   file=readFileSync(join(here,'ranges',name)),q=JSON.parse(file),s=q.stats,bits=inflateSync(Buffer.from(q.possible_zlib_base64,'base64'));
 req(q.rule_sha256===request.rule_sha256&&q.solver_sha256===request.cpp_sha256&&q.frozen_signed_mask===request.absolute_sha256,'research identity');
 req(q.incidence_labels_sha256==='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc','membership labels');
 req(s.begin===lo&&s.end===hi&&s.visited===hi-lo&&bits.length===now.length&&sha(bits)===q.possible_sha256,'range checksum');
 for(let i=0;i<now.length;i++)now[i]|=bits[i];
 for(const k of ['visited','disjoint','consistent_prescriptions','supports','templates','hosts_tightened_by_rules','templates_removed_by_rules','scalar_rows_checked'])stats[k]=(stats[k]??0)+s[k];
 receipts.push({name,sha256:sha(file),positive_sha256:q.possible_sha256});
}
req(stats.visited===925771&&stats.disjoint===130954,'global space coverage');
const scalar=get(join(here,'scalar-all-638103.json'));
req(scalar.positive_sha256===sha(now)&&scalar.stats.scalar_rows_checked===90514,'independent whole-space audit');
for(const key of ['visited','disjoint','consistent_prescriptions','supports','templates','hosts_tightened_by_rules','templates_removed_by_rules'])
 req(scalar.stats[key]===stats[key],'independent finite-census or rule mismatch');
req(JSON.stringify(scalar.ranges)===JSON.stringify(receipts.map(r=>[r.name,r.sha256])),'scalar receipt range mismatch');
for(let i=0;i<now.length;i++)req(!(now[i]&~old[i]),'new nonnative mask admits an old impossible template');
const latest=process.argv[3]==='638148',upgrade=process.argv[3]==='638121';
if(process.argv[3]&&!upgrade&&!latest)throw Error('Unknown native snapshot');
const oldNative=get(resolve(here,'../../template-bank/joint-independent/global-cap/native-36-all-signed-gluings.json'));
const moreNative=upgrade?get(resolve(here,'../../template-bank/joint-independent/global-cap/native-after-four-conditional-capacity-obstructions.json')):null;
const latestNative=latest?get(resolve(here,'../../template-bank/joint-independent/global-cap/native-36-after-seven-fragment-obstructions.json')):null;
const native=latestNative??moreNative??oldNative;
const nativeBits=inflateSync(Buffer.from(native.positive_zlib_base64,'base64'));
req(sha(nativeBits)===(latest?'749c155e28bf1814d0a4d7c6892527373d12649ae052b6216fe974b0015599eb':upgrade?'26541d907ae39869a90685dad49761b4d4caab2919fdc10946ab25e5407b6cdb':'9150b29e062805c7c0da80240a207dc1b527215be7bf67dff30ba6a3ec47d577'),'native 60002-host envelope');
const joined=Buffer.from(now);for(let i=0;i<joined.length;i++)joined[i]|=nativeBits[i];
const work=mkdtempSync(join(tmpdir(),'w102-host-union-'));
let absolute;
try{execFileSync(process.execPath,[join(here,'export.mjs'),work]);absolute=readFileSync(join(work,'forbidden.bin'));}finally{rmSync(work,{recursive:true,force:true});}
const {A,native:original}=loadInputs(),N=2187,missing=[],delta=Buffer.alloc(now.length),isSet=(b,d,t)=>{const k=d*N+t;return b[k>>3]>>(k&7)&1;};
if(upgrade){
 const six=[...moreNative.four_global_antecedents,...moreNative.additional_unsupported_long_orbits.map(r=>[r.d,r.t])];
 req(six.length===6,'six newly proved global exclusions');
 for(const [d,t]of six)for(const e of [d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]]){
   const k=e*N+t;absolute[k>>3]|=1<<(k&7);
 }
 req(sha(absolute)===moreNative.global_sha256&&moreNative.global_signed_cells===638121,'newer bare signed universe');
}
if(latest){
 const fixed=inflateSync(Buffer.from(latestNative.global_zlib_base64,'base64'));
 req(fixed.length===absolute.length&&sha(fixed)==='956a754fee963bbf01c4795194cee9f7db2570009b4dff1a2ea230b5ddf9c7ae'&&latestNative.final_native_rows===59987,'latest native universe');
 for(let i=0;i<absolute.length;i++)req(!(absolute[i]&~fixed[i]),'latest native ledger is missing a prior exclusion');
 absolute=fixed;
}
let elementary=0,compatible=0,eligible=0,supported=0;
for(let d=1;d<N;d++)if(A.rep[d]===d)for(let t=1;t<N;t++){
 const a=A.rep[A.plus(d,t)],b=A.rep[A.minus(d,t)];if(A.rep[t]===d||a<=d||b<=d)continue;
 elementary++;
 const es=[d,a,b];if(original.get(A.rep[t])===0||es.some(e=>original.has(e)&&original.get(e)!==t))continue;
 compatible++;if(es.some(e=>isSet(absolute,e,t)))continue;
 eligible++;const support=es.map(e=>isSet(joined,e,t));req(support.every(v=>v===support[0]),'the three signed arms disagree');
 if(support[0]){supported++;continue;}missing.push([d,t]);
 for(const e of es){const k=e*N+t;delta[k>>3]|=1<<(k&7);}
}
req(elementary===795704&&compatible===578772&&eligible-supported===missing.length,'signed orbit accounting');
const count=b=>b.reduce((s,v)=>s+v.toString(2).replaceAll('0','').length,0);
req(count(absolute)===(latest?638148:upgrade?638121:638103)&&count(delta)===3*missing.length,'delta count');
for(let i=0;i<absolute.length;i++)absolute[i]|=delta[i];
const packet={specimen:323,scope:'All nonnative and native vector hosts under the frozen 638103-cell constraints. Absence excludes the signed family globally; a supported signed cell remains an upper bound.',ranges:receipts,nonNative:stats,nonnative_search_input:638103,independent_signed_row_checks:scalar.stats.scalar_rows_checked,native_rows:latest?59987:upgrade?59997:60002,input_cells:latest?638148:upgrade?638121:638103,non_native_mask_sha256:sha(now),native_mask_sha256:sha(nativeBits),host_union_sha256:sha(joined),eligible,supported,missing_families:missing,new_cells:count(delta),union_cells:count(absolute),union_sha256:sha(absolute),delta_sha256:sha(delta),delta_zlib_base64:deflateSync(delta,{level:9}).toString('base64')};
writeFileSync(out,JSON.stringify(packet)+'\n');console.log(JSON.stringify({stats,eligible,supported,miss:missing.length,union:packet.union_cells,sha256:packet.union_sha256}));
