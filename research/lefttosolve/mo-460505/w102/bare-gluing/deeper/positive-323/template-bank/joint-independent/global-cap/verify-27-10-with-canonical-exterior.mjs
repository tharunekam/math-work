import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {dirname,join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {anchoredPencils,alternatingNativeClosure} from './native-conditional-ledger.mjs';
import {promoteMarkedPlane} from './conditional-native-certified-fragments.mjs';

const [binaryDir,outFile]=process.argv.slice(2);if(!binaryDir)throw Error('usage: node verify-27-10-with-canonical-exterior.mjs BASE_INPUT_DIR [PHYSICAL_LEDGER_OUTPUT]');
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

const root=file('three-conditional-native-domains.json').prefixes[0].fixed[0],initial=anchoredPencils(g,{K,st:flags},[root],'69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e',sha);
const partial=alternatingNativeClosure(g,initial.state,bare,[root],sha);
if(partial.conflict)throw Error('older 27#10 partial ledger');
const expected=file('native-27-10-marked-exterior-931.json');
const upgraded=promoteMarkedPlane(g,partial.state,partial.physical,bare,[root],sha,[931]);
if(upgraded.conflict){if(JSON.stringify(expected.conflict)!==JSON.stringify(upgraded.conflict))throw Error('unreproduced contradiction');}
else {if(expected.conflict||sha(upgraded.physical)!==expected.full_physical_sha256)throw Error('wrong complete marked physical ledger');if(outFile)writeFileSync(outFile,upgraded.physical);}
console.log(JSON.stringify({steps:upgraded.steps.length,conflict:upgraded.conflict||null,physical_sha256:expected.full_physical_sha256||null}));
