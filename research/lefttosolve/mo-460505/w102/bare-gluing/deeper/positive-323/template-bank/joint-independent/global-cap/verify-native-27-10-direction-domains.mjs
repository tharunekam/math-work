import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import './node-base64-compat.mjs';
import {rebuildNativeRows} from './native-quotient-enumeration.mjs';
import {anchoredPencils} from './native-conditional-ledger.mjs';
import {allPhysicalSignedCells,directionDomains} from './native-complete-direction-domains.mjs';

const [binaryDir,physicalOut]=process.argv.slice(2);
if(!binaryDir)throw Error('usage: node verify-native-27-10-direction-domains.mjs BINARY_DIR [PHYSICAL_FLAGS_OUTPUT]');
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

const native=file('native-36-original-survivor-bitmaps.json');
const data=file('native-short-equivalences-and-1996.json');
const disjunction=file('native-27-10-disjunctive-native-domains.json');
const bits=disjunction.supports.map(x=>Buffer.from(x.survivor_bitmap,'base64'));
const rows=Array.from({length:36},()=>[]);
const checked=rebuildNativeRows(data.coordinate_catalogue,native.supports,rows.map(()=>new Set()),m=>{
 const k=m.id-1;if(bits[m.support][k>>3]&(1<<(k&7)))rows[m.support].push(m);
});
if(sha(checked.output)!==native.possible_signed_sha256||rows.reduce((n,a)=>n+a.length,0)!==24709)throw Error('native domains');
const root=rows[27][0];if(rows[27].length!==1||root.id!==10)throw Error('native root');
const physicalExpected=file('native-27-10-complete-physical-forbidden-sums.json');
const signedExpected=file('native-27-10-all-direction-domains.json');
const obtained=anchoredPencils(g,{K,st:flags},[root],physicalExpected.physical_input,sha);
const P=allPhysicalSignedCells(g,obtained.state.physical);
if(P.comparisons!==physicalExpected.combinations_checked||sha(P.mask)!==physicalExpected.all_physical_signed_sha256)throw Error('conditional physical signed mask');
if(physicalOut)writeFileSync(physicalOut,obtained.state.physical);
const absolute=json(resolve(here,'../../../global-vector-hosts/absolute-signed-635162.json'));
const A=inflateSync(Buffer.from(absolute.bitmask_zlib_base64,'base64'));
if(sha(A)!=='9ffb917eb0bcf1aff0ee780e3f70d4eb902c348fd32c468a21c00a896f6af4ad')throw Error('absolute signed mask');
const result=directionDomains(g,data.coordinate_catalogue,rows,root,A,P.mask);
if(result.conflict||sha(result.possible)!==signedExpected.positive_signed_sha256||JSON.stringify(result.remaining_native_rows)!==JSON.stringify(signedExpected.remaining_native_rows)||JSON.stringify(result.counts)!==JSON.stringify(signedExpected.counts))throw Error('full signed domains');
console.log(JSON.stringify({comparisons:P.comparisons,physical_signed_sha256:sha(P.mask),possible_signed_sha256:sha(result.possible),conditional_native_rows:result.remaining_native_rows.reduce((a,b)=>a+b,0)}));
