import {readFileSync,writeFileSync} from 'node:fs';
import {join,dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import './node-base64-compat.mjs';
import {propagateClassCosets} from './conditional-native-class-cosets.mjs';
import {rebuildNativeRows} from './native-quotient-enumeration.mjs';
import {projectSignedPrefix,makeReceipt} from './project-residual-native-prefix.mjs';

const [directory,rawId,output]=process.argv.slice(2);
if(!output)throw Error('node replay-native-class-cosets.mjs BINARY_INPUT_DIRECTORY root|SIGNED_SECONDARY output.json');
const here=dirname(fileURLToPath(import.meta.url)), short=resolve(here,'../../..','short-domain');
const json=p=>JSON.parse(readFileSync(p)), data=n=>json(join(here,n)), sha=x=>createHash('sha256').update(x).digest('hex');
const N=2187,F=3481,V=N*F,bytes=n=>readFileSync(join(directory,n));
const labels=bytes('labels.bin'),st=bytes('flags.bin'),geometry=bytes('geometry.bin');
if(sha(labels)!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'||sha(st)!=='02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede'||sha(geometry)!=='2f5722dcfb1c631ee53742ddaefdfe3353d1049ab3eefd1c89738e4a3921600a')throw Error('unverified historical input');
const K=new Uint32Array(V),D=new Int16Array(N),table=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
for(let i=0;i<V;i++)K[i]=labels.readUInt32LE(4*i);
for(let d=0;d<N;d++)D[d]=geometry.readInt16LE(2*d);
for(let a=0;a<N;a++)for(let b=0;b<N;b++)table[a*N+b]=(a+b)%3+3*table[(a/3|0)*N+(b/3|0)];
const add=(a,b)=>table[a*N+b];
for(let d=0;d<N;d++){opp[d]=add(d,d);rep[d]=Math.min(d,opp[d]);}
const g={N,F,K,D,st,add,sub:(a,b)=>add(a,opp[b]),opp,rep};
const bare=Buffer.concat([0,1150,2300,3450].map(i=>inflateSync(Buffer.from(json(join(short,'bare-physical-flags-'+i+'.json')).flags_zlib_base64,'base64'))));
if(sha(bare)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('bare physical table mismatch');
const parent=data('three-conditional-native-domains.json').prefixes[0],root=parent.fixed[0];
const first=propagateClassCosets(g,bare,[root]);
const id=rawId==='root'?null:Number(rawId);
if(id!==null&&![4010,4009,3063,3809].includes(id))throw Error('secondary not reserved for this calculation');
if(id&&!first.stable)throw Error('root did not stabilize');
const fixed=[root];let earlier;
if(id){
 const part=data('native-27-10-signed-215-partition.json'),allowed=new Map(part.remaining_with_allowed_support29_rows);
 for(const [[lo,hi]]of part.twenty_range_sources){
   const name='native-27-10-deep-19-'+String(lo).padStart(3,'0')+'-'+String(hi).padStart(3,'0')+'.json';
   const v=data(name).records.find(q=>q.support19===id);
   if(v){earlier={id,model:v.model,eligible29:allowed.get(id),w:(v.leaf.all_29_direct_witnesses||[]).filter(x=>x[1][0]==='forbidden_signed_cell').map(x=>x[1].slice(1))};fixed.push(v.model);break;}
 }
 if(!earlier)throw Error('missing original physical row');
}
const result=id?propagateClassCosets(g,first.physical,fixed):first;
const receipt={specimen:323,source:'edf00a1e6c586a1af299aa82d799af41e780aead',native_conditions:fixed.map(v=>[v.support,v.id]),
 bare_physical_sha256:sha(bare),base_equivalences_sha256:sha(labels),mandatory_nonvector_ranks:'940e1bac0b7d89a705e577bbcec4c42bccfb4fc4',
 converged:result.stable,history:result.history||result.completed_history,conflict:result.conflict||null,current:result.current||null};
if(result.stable){
 receipt.physical_sha256=sha(result.physical);
 if(id){
  const base=data('native-short-equivalences-and-1996.json'),all36=data('native-36-original-survivor-bitmaps.json'),masks=parent.allowed_by_support.map(a=>Buffer.from(a[2],'base64')),rows=Array.from({length:36},()=>[]);
  const rebuilt=rebuildNativeRows(base.coordinate_catalogue,all36.supports,Array.from({length:36},()=>new Set()),m=>{
    if(masks[m.support][(m.id-1)>>3]&(1<<((m.id-1)&7)))rows[m.support].push(m);
  });
  if(sha(rebuilt.output)!==all36.possible_signed_sha256)throw Error('signed native catalogue mismatch');
  const q=projectSignedPrefix(base.coordinate_catalogue,result.physical,rows.map((d,i)=>[i,d]),fixed,earlier);
  receipt.global_domain_projection=makeReceipt(earlier,q,rows.reduce((n,d,i)=>n+([19,27].includes(i)?0:d.length),0),sha);
 }
}
writeFileSync(output,JSON.stringify(receipt)+'\n');console.log(JSON.stringify({condition:receipt.native_conditions,conflict:receipt.conflict,physical_sha256:receipt.physical_sha256}));
