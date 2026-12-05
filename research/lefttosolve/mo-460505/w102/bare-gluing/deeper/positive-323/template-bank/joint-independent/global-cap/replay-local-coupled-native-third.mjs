import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import './node-base64-compat.mjs';
import {rebuildNativeRows} from './native-quotient-enumeration.mjs';
import {anchoredPencils,alternatingNativeClosure} from './native-conditional-ledger.mjs';
import {projectSignedPrefix} from './project-native-fixed-models.mjs';

const [binaryDir,idArg,choiceArg,output]=process.argv.slice(2);
if(!output)throw Error('node replay-local-coupled-native-third.mjs INPUT_DIR SECONDARY_ID THIRD_ID OUTPUT');
const id=Number(idArg),choice=Number(choiceArg);
if(![4010,4009,3063,3809].includes(id))throw Error('unknown secondary reservation');
const here=dirname(fileURLToPath(import.meta.url)),central=resolve(here,'../../..','short-domain');
const json=p=>JSON.parse(readFileSync(p)),file=n=>json(join(here,n)),sha=d=>createHash('sha256').update(d).digest('hex');
const N=2187,F=3481,V=N*F,labels=readFileSync(join(binaryDir,'labels.bin')),flags=readFileSync(join(binaryDir,'flags.bin')),raw=readFileSync(join(binaryDir,'geometry.bin'));
if(sha(labels)!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'||sha(flags)!=='02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede'||sha(raw)!=='2f5722dcfb1c631ee53742ddaefdfe3353d1049ab3eefd1c89738e4a3921600a')throw Error('untrusted base inputs');
const K=new Uint32Array(V),D=new Int16Array(N),T=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
for(let k=0;k<V;k++)K[k]=labels.readUInt32LE(4*k);
for(let k=0;k<N;k++)D[k]=raw.readInt16LE(2*k);
for(let a=0;a<N;a++)for(let b=0;b<N;b++)T[a*N+b]=(a+b)%3+3*T[(a/3|0)*N+(b/3|0)];
const add=(a,b)=>T[a*N+b];for(let i=0;i<N;i++){opp[i]=add(i,i);rep[i]=Math.min(i,opp[i]);}
const g={K,st:flags,N,F,D,rep,opp,add,sub:(x,y)=>add(x,opp[y])};
const bare=Buffer.concat([0,1150,2300,3450].map(i=>inflateSync(Buffer.from(json(join(central,'bare-physical-flags-'+i+'.json')).flags_zlib_base64,'base64'))));
if(sha(bare)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('bare physical input');
const frozen=file('three-conditional-native-domains.json').prefixes[0],root=frozen.fixed[0],native=file('native-36-original-survivor-bitmaps.json'),data=file('native-short-equivalences-and-1996.json'),rows=Array.from({length:36},()=>new Map()),bits=frozen.allowed_by_support.map(o=>Buffer.from(o[2],'base64'));
const checked=rebuildNativeRows(data.coordinate_catalogue,native.supports,rows.map(()=>new Set()),m=>{const b=m.id-1;if(bits[m.support][b>>3]&(1<<(b&7)))rows[m.support].set(m.id,m);});
if(sha(checked.output)!==native.possible_signed_sha256)throw Error('native geometry hash');
const all=rows.map((m,s)=>[s,[...m.values()]]),parent=file('native-27-10-signed-215-partition.json');
let record;for(const [[lo,hi]]of parent.twenty_range_sources){const found=file('native-27-10-deep-19-'+String(lo).padStart(3,'0')+'-'+String(hi).padStart(3,'0')+'.json').records.find(q=>q.support19===id);if(found){record=found;break;}}
if(!record)throw Error('missing signed historical record');
const earlier={id,eligible29:record.leaf.signed_29_survivors,w:(record.leaf.all_29_direct_witnesses||[]).filter(x=>x[1][0]==='forbidden_signed_cell').map(e=>e[1].slice(1))};
const rootA=anchoredPencils(g,{K,st:flags},[root],'69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e',sha);
const rootS=alternatingNativeClosure(g,rootA.state,bare,[root],sha);
if(rootS.conflict)throw Error('root contradicts earlier ledger');
const fixed=[root,record.model],old=anchoredPencils(g,rootA.state,fixed,record.leaf.physical_sha256,sha);
const current=alternatingNativeClosure(g,old.state,rootS.physical,fixed,sha);
if(current.conflict)throw Error('parent contradicts historical coupled case');
const parentScan=projectSignedPrefix(data.coordinate_catalogue,current.physical,all,fixed,earlier);
if(parentScan.conflict)throw Error('parent projection contradiction');
const sortDomains=ds=>ds.slice().sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]),ordered=sortDomains(parentScan.domains),[support,domain]=ordered[0];
if(!domain.includes(choice))throw Error('third model is not in the complete minimal mandatory domain');
const shrunk=ordered.map(([s,ids])=>[s,ids.map(i=>rows[s].get(i))]),fixed3=[...fixed,rows[support].get(choice)];
const state=alternatingNativeClosure(g,current.state,current.physical,fixed3,sha);
const result={specimen:323,conditions:[[27,10],[19,id],[support,choice]],independent_pencil_anchor:record.leaf.physical_sha256,
 parent_enhanced_physical_sha256:sha(current.physical),ledger_source:'1e71ce911a1d631460ae10f09a9f63cab25c9464',
 signed_projection_source:'4d3df8b86eeb41f9d5ddfcff7fde0079fbe44ef4',steps:state.checks};
if(state.conflict){result.outcome='physical contradiction';result.conflict=state.conflict;}
else {
 result.physical_sha256=sha(state.physical);result.converged=state.stable;
 const screen=projectSignedPrefix(data.coordinate_catalogue,state.physical,shrunk,fixed3,earlier);
 if(screen.conflict){result.outcome='physical contradiction';result.conflict=screen.conflict;result.native_screen={conflict:screen.conflict};}
 else{
  const masks=screen.domains.map(([s,ids])=>{const b=Buffer.alloc(Math.ceil(Math.max(0,...ids)/8));for(const n of ids)b[(n-1)>>3]|=1<<((n-1)&7);return [s,ids.length,b.toString('base64')];});
  const w=screen.conditional_signed_cell_witnesses;
  result.native_screen={signed_support_domains:masks,conditional_signed_negatives:w.length,conditional_signed_witness_sha256:sha(Buffer.from(JSON.stringify(w))),
      sample_conditional_witnesses:w.slice(0,12),projection_operations:screen.physical_deductions};
  result.narrowest_fourth=sortDomains(screen.domains)[0];result.outcome=result.narrowest_fourth[1].length?'bounded unresolved':'empty fourth support';
 }
}
writeFileSync(output,JSON.stringify(result)+'\n');
console.log(JSON.stringify({fixed:result.conditions,result:result.outcome,fourths:result.narrowest_fourth?.[1]?.length}));
