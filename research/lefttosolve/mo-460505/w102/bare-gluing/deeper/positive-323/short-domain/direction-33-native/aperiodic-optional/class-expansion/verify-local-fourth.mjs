import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {physicalSignedCase} from './verify-physical-delta.mjs';
import {fixedNativeInputs,survivingMandatoryDomain} from './verify-next-domain.mjs';
import {inputs} from '../search-optional.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');

export function directPhysical(g,flags,hosts){
 const {N,F,rep,opp,sub,add}=g,T=g.D.slice();for(const host of hosts)for(const[d,t]of host){if(T[d]>=0&&T[d]!==t)throw Error('conflicting signed input');T[d]=T[opp[d]]=t;}
 let added=0;const strengthened=[];
 for(let f=0;f<F;f++){const P=[],have=new Set(),proof=new Map();for(let x=0;x<N;x++)if(flags[f*N+x]===1){have.add(x);P.push(x);}const initial=P.length;
  for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){const x=P[j],y=P[i],d=rep[sub(x,y)],t=T[d];if(t<0)continue;const z=sub(t,add(x,y));if(have.has(z))continue;proof.set(z,[x,y,d,t,z]);have.add(z);P.push(z);
   if(flags[f*N+z]===2||P.length===28){const negative=flags[f*N+z]===2,terminal=negative?[z]:P.slice(0,28),trace=[],used=new Set();const need=v=>{if(used.has(v)||!proof.has(v))return;used.add(v);const q=proof.get(v);need(q[0]);need(q[1]);trace.push(q);};for(const v of terminal)need(v);return {status:'excluded',fragment:f,reason:negative?'exterior':'capacity',terminal,trace};}
  }
  if(P.length>initial){added+=P.length-initial;strengthened.push([f,P.slice(initial)]);}
 }
 return {status:'bounded',additional:added,strengthened};
}

export function auditDirect(g,flags,hosts,certificate){const{N,add,sub,rep,opp}=g,T=g.D.slice();for(const H of hosts)for(const[d,t]of H)T[d]=T[opp[d]]=t;const f=certificate.fragment,M=new Set();for(let i=0;i<N;i++)if(flags[f*N+i]===1)M.add(i);
 for(const[x,y,d,t,z]of certificate.trace){if(x===y||!M.has(x)||!M.has(y)||d!==rep[sub(x,y)]||T[d]!==t||add(z,add(x,y))!==t)throw Error('direct physical join does not replay');M.add(z);}
 const W=certificate.terminal;if(!W.every(x=>M.has(x)))throw Error('unproved membership');if(certificate.reason==='exterior'){if(W.length!==1||flags[f*N+W[0]]!==2)throw Error('exterior not established');}else if(certificate.reason==='capacity'){if(W.length!==28||new Set(W).size!==28)throw Error('invalid point count');}else throw Error('bad contradiction');return certificate.trace.length;}

export function localLineFlags(g,base,hosts,extra){
 const {N,F,add,sub,opp}=g,T=g.D.slice();for(const H of hosts)for(const[d,t] of H){if(T[d]>=0&&T[d]!==t)throw Error('Signed conflict');T[d]=T[opp[d]]=t;}
 const available=[];for(let d=1;d<N;d++)if(T[d]>=0)available.push(d);
 const flags=base.slice(),par=new Uint16Array(N),value=new Uint8Array(N);for(const [f,pts]of extra)for(const p of pts){if(flags[f*N+p]===2)throw Error('Known exterior');flags[f*N+p]=1;}
 let edges=0,added=0,merges=0;for(let f=0;f<F;f++){const b=f*N;for(let x=0;x<N;x++)par[x]=x;value.fill(0);
  const root=a=>{while(par[a]!==a){par[a]=par[par[a]];a=par[a];}return a;};
  for(let x=0;x<N;x++)if(flags[b+x]===1)for(const d of available){const y=add(x,d),z=sub(T[d],add(x,y));if(y>=z)continue;edges++;let a=root(y),c=root(z);if(a!==c){if(a>c)[a,c]=[c,a];par[c]=a;merges++;}}
  for(let x=0;x<N;x++)value[root(x)]|=flags[b+x];
  for(let x=0;x<N;x++){const v=value[root(x)];if(v===3)throw Error('Direct fixed point and a class disagree; extract this separate contradiction');if(v===1&&flags[b+x]!==1)throw Error('Signed joins had not stabilized');if(v===2&&!flags[b+x]){flags[b+x]=2;added++;}}
 }return {flags,edges,merges,added};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const k=1664,i=19,E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},flags=physicalSignedCase(k,i),prefix='./fixed-binary-1664/',
 eligible=read(prefix+'capacity-019-all56.json').retained,short=read(prefix+'signed-joins-019-last21.json'),ids=process.argv.slice(2).map(Number),
 root=read('../../primary-1664-native-35.json').cases[i],{bank,prior}=fixedNativeInputs(k);
 assert.deepEqual(short.previously_remaining,eligible);assert.equal(hash(flags),short.source_physical);
 for(const id of ids){
  assert.ok(eligible.includes(id));const v=bank.find(r=>r.support===0&&r.id===id);assert.ok(v);
  const hosts=[E.primary,root.cells,v.cells],r=directPhysical(g,flags,hosts),brief=short.rows.find(x=>x[0]===id)[1];
  if(r.status==='excluded'){r.joins=auditDirect(g,flags,hosts,r);assert.deepEqual(r,brief);continue;}
  assert.deepEqual(brief,{status:'bounded',additional_true_members:r.additional,affected_fragments:r.strengthened.length});
  const local=localLineFlags(g,flags,hosts,r.strengthened),rec=read(prefix+'case-019-third/row-'+id+'.json');
  assert.deepEqual(rec.third_cells,v.cells);assert.equal(rec.input_physical,hash(flags));
  assert.deepEqual(rec.local_signed_closure,{extra_positive:r.additional,extra_exterior:local.added,edges:local.edges,merges:local.merges,physical_flags:hash(local.flags)});
  const out=survivingMandatoryDomain(g,hosts,local.flags,prior,bank,filterNativeUniverse,testTwoHosts,verifyTwoHostPencil);
  assert.equal(hash(out.negative),rec.signed_mask);assert.deepEqual(out.receipt,rec.fourth);assert.equal(rec.status,out.receipt.retained.length?'bounded_fourth':'excluded_fourth');
  console.log(JSON.stringify({third:id,status:rec.status,fourth:rec.fourth.mandatory_support,retained:rec.fourth.retained}));
 }
}
