import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {join,resolve} from 'node:path';
import {signed33Inputs,equal,json} from './verify-native-35.mjs';
import {project} from './project-all-fragments.mjs';

const sha=a=>createHash('sha256').update(a).digest('hex');
export function verifyMarkedPlane(input,k) {
 const {g,first,here,home}=input,N=g.N,V=g.N*g.F,old=input.state;
 const cert=json(join(here,'p1-conditional-consequences.json')),bound=cert.primary_models.find(r=>r.template===k);
 const bare=json(join(home,'bare-physical-flags-0.json'));
 const slab=inflateSync(Buffer.from(bare.flags_zlib_base64,'base64'));
 equal(sha(slab),bare.sha256,'bare physical shard');
 const row=Uint8Array.from(slab.subarray(2*N,3*N)),overlay=json(resolve(home,'../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
 const forces=new Map();
 function mark(i,n){const c=old.K[i],v=forces.get(c);if(v!==undefined&&v!==n)throw Error('contradictory initial signs');forces.set(c,n);}
 for(const i of overlay.new_exterior_indices){mark(i,2);if(i>=2*N&&i<3*N){if(row[i-2*N])throw Error('overlay not new');row[i-2*N]=2;}}
 equal(sha(row),cert.canonical_P1_before.row_sha256,'canonical nine-point P1');
 for(let x=0;x<N;x++)if(row[x])mark(2*N+x,row[x]);
 const flags=Uint8Array.from(old.flags,(v,i)=>{const t=forces.get(old.K[i]);if(t&&v&&t!==v)throw Error('incorrect marked-class propagation');return t||v;});
 let state={K:old.K,flags};
 for(const wave of bound.rounds){state=project(g,{...state,hosts:[first],extra:[]});if(state.failure)throw Error('unexpected earlier failure');
   equal([sha(new Uint8Array(state.K.buffer)),sha(state.flags)],[wave.classes,wave.physical],'augmented primary wave');}
 equal(bound.rounds.at(-1).physical,bound.rounds.at(-2).physical,'marked fixed point');
 const extra=[];for(let x=0;x<N;x++)if(!row[x]&&state.flags[2*N+x]===2)extra.push(x);
 equal(extra,bound.additional_canonical_P1_exteriors,'all new exterior labels');
 const common=cert.primary_models[0].additional_canonical_P1_exteriors.filter(x=>cert.primary_models[1].additional_canonical_P1_exteriors.includes(x));
 equal(common,cert.new_canonical_P1_exteriors_common,'intersection of marked-plane nonmembers');
 equal(common.map(x=>g.add(x,1541)).sort((a,b)=>a-b),cert.new_original_P1_exteriors_common,'original marked coordinates');
 const seen=new Set(),short=[];let cells=0;
 for(const e of cert.physical_evidence){
   const [d,t]=e,[f,x,y,z]=e[k===1660?2:3];
   if(f<0||f>=g.F||new Set([x,y,z]).size!==3||![x,y,z].every(a=>Number.isInteger(a)&&a>=0&&a<N))throw Error('bad physical labels');
   equal([state.flags[N*f+x],state.flags[N*f+y],state.flags[N*f+z]],[1,1,2],'two members and an exterior');
   equal(g.add(x,g.add(y,z)),t,'signed total');
   const axes=[...new Set([g.rep[g.sub(x,y)],g.rep[g.sub(y,z)],g.rep[g.sub(z,x)]])].sort((a,b)=>a-b);
   if(axes[0]!==d||axes.length!==(t?3:1)||seen.has(N*d+t))throw Error('duplicate or invalid orbit');
   seen.add(N*d+t);cells+=axes.length;if(!t)short.push(d);
 }
 equal([seen.size,cells,short],[199,593,[901,1367]],'case totals');
 return {template:k,exterior:extra.length,common_P1_membership_exclusions:common.length,independent_positive_witnesses:seen.size,conditional_signed_cells:cells};
}
const [directory,value]=process.argv.slice(2),k=Number(value);
if(!directory||![1660,1664].includes(k))throw Error('Usage: node verify-p1-consequences.mjs BARE_INPUTS 1660|1664');
console.log(JSON.stringify(verifyMarkedPlane(signed33Inputs(directory,k),k)));
