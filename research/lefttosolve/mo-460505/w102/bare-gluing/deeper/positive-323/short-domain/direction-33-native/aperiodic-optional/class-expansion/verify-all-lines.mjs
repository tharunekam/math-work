import fs from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
import {ambientStart} from '../../ambient-pencils/verify-ambient.mjs';
const hash=b=>createHash('sha256').update(b).digest('hex');
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url)));

export function binaryRound(g,K,flags,hosts,reverse=false){
 const {N,F,add,sub,opp}=g,V=K.length,parent=new Uint32Array(V),ds=g.D.slice();for(const host of hosts)for(const [d,t] of host){if(ds[d]>=0&&ds[d]!==t)throw Error('Different physical sum on same direction');ds[d]=ds[opp[d]]=t;}
 const directions=[];for(let d=1;d<N;d++)if(ds[d]>=0)directions.push(d);
 for(let j=0;j<V;j++)parent[j]=j;const root=x=>{while(x!==parent[x]){parent[x]=parent[parent[x]];x=parent[x];}return x;};let merges=0,edges=0,positives=0;
 function enumerate(fn){for(let fi=0;fi<F;fi++){const f=reverse?F-1-fi:fi,b=f*N;
  for(let ai=0;ai<N;ai++){const a=reverse?N-1-ai:ai;if(flags[b+a]!==1)continue;
   for(let di=0;di<directions.length;di++){const d=directions[reverse?directions.length-1-di:di],y=add(a,d),t=ds[d],z=sub(t,add(a,y));
    if(y>=z)continue;fn(f,a,d,y,z,t,b+y,b+z);
   }}
 }}
 enumerate((f,a,d,y,z,t,i,j)=>{edges++;let x=root(K[i]),w=root(K[j]);if(x===w)return;if(x>w)[x,w]=[w,x];parent[w]=x;merges++;});
 const flagsByRoot=new Uint8Array(V),labels=new Uint32Array(V),updated=new Uint8Array(V);let conflict=-1;
 for(let i=0;i<V;i++){const c=labels[i]=root(K[i]);flagsByRoot[c]|=flags[i];if(flagsByRoot[c]===3&&(conflict<0||c<conflict))conflict=c;}
 if(conflict>=0){
  const adj=new Map(),positive=new Map(),negative=new Set();for(let i=0;i<V;i++)if(labels[i]===conflict){if(flags[i]===1)positive.set(K[i],i);if(flags[i]===2)negative.add(K[i]);}
  enumerate((f,a,d,y,z,t,i,j)=>{const x=K[i],w=K[j];if(x===w||labels[i]!==conflict)return;if(!adj.has(x))adj.set(x,[]);if(!adj.has(w))adj.set(w,[]);adj.get(x).push([w,[f,a,y,z,t]]);adj.get(w).push([x,[f,a,z,y,t]]);});
  const queue=[...positive.keys()],before=new Map(queue.map(x=>[x,null]));let end=-1;
  for(let h=0;h<queue.length&&end<0;h++){const x=queue[h];if(negative.has(x)){end=x;break;}for(const [w,rule]of adj.get(x)||[])if(!before.has(w)){queue.push(w);before.set(w,[x,rule]);}}
  if(end<0)throw Error('No physical path through conflicting signed equivalences');const path=[];let x=end;while(before.get(x)!==null){const [w,r]=before.get(x);path.push(r);x=w;}
  let minus=-1;for(let i=0;i<V;i++)if(K[i]===end&&flags[i]===2){minus=i;break;}
  return {conflict:{positive:positive.get(x),negative:minus,path:path.reverse()},edges,merges};
 }
 let positive=0,negative=0,oldPositive=0;
 for(let i=0;i<V;i++){updated[i]=flagsByRoot[labels[i]];if(flags[i]===1)oldPositive++;if(updated[i]&&!flags[i]){if(updated[i]===1)positive++;else negative++;}}
 return {K:labels,flags:updated,edges,merges,positive,negative,oldPositive};
}

export function inspectBinary(g,K,flags,hosts,obstruction){
 const {N,add,sub,rep,opp}=g,ds=g.D.slice();for(const host of hosts)for(const [d,t] of host)ds[d]=ds[opp[d]]=t;
 const {positive,negative,path}=obstruction;if(flags[positive]!==1||flags[negative]!==2)throw Error('Wrong endpoint polarity');
 let c=K[positive];for(const [f,a,x,y,t]of path){if(flags[f*N+a]!==1||c!==K[f*N+x]||a===x||a===y||x===y||ds[rep[sub(a,x)]]!==t||add(a,add(x,y))!==t)throw Error('Incorrect signed equivalence edge');c=K[f*N+y];}if(c!==K[negative])throw Error('Exterior endpoint in different physical class');
 return path.length;
}

function decodePhysical(summary){const raw=Buffer.from(summary.ordered_new_exteriors_base64,'base64'),a=[];let n=0,s=1,prev=-1;
 for(const t of raw){n+=(t&127)*s;if(t&128){s*=128;continue;}prev+=n+1;a.push(prev);n=0;s=1;}if(s!==1||a.length!==summary.physical_exteriors)throw Error('Incorrect physical membership ledger');return a;}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,v]=process.argv.slice(2),k=Number(v);
 if(!directory||![1660,1664].includes(k))throw Error('Usage: node verify-all-lines.mjs INPUT_DIRECTORY 1660|1664');
 const {E,g,state}=ambientStart(directory,k),primary=E.primary,proof=read('all-lines-primary-'+k+'.json'),
 prior=read('primary-'+k+'-physical.json').result,original=state.flags.slice();
 for(const j of decodePhysical(prior)){assert.equal(original[j],0);original[j]=2;}
 assert.equal(hash(original),proof.initial_flags);assert.equal(hash(original),prior.full_flags_sha256);
 assert.equal(hash(new Uint8Array(state.K.buffer)),proof.initial_classes);
 let K=state.K,flags=original;
 for(const w of proof.waves){
  if(w.physical_path){assert.equal(inspectBinary(g,K,flags,[primary],w.physical_path),w.checked_steps);break;}
  const r=binaryRound(g,K,flags,[primary],true);
  assert.equal(r.conflict,undefined);assert.equal(r.edges,w.edges);assert.equal(r.merges,w.merges);
  assert.equal(r.positive,w.positive);assert.equal(r.negative,w.negative);assert.equal(r.oldPositive,w.old_positive);
  assert.equal(hash(r.flags),w.flags);assert.equal(hash(new Uint8Array(r.K.buffer)),w.classes);
  K=r.K;flags=r.flags;
 }
 if(proof.status==='closed'){
  assert.equal(proof.waves.at(-1).positive,0);
  const decoded=original.slice();let value=0,scale=1,last=-1,positive=0,negative=0;
  for(const byte of Buffer.from(proof.delta_base64,'base64')){value+=(byte&127)*scale;if(byte&128){scale*=128;continue;}last+=Math.floor(value/2)+1;const sign=1+value%2;assert.equal(decoded[last],0);decoded[last]=sign;if(sign===1)positive++;else negative++;value=0;scale=1;}
  assert.equal(scale,1);assert.equal(hash(decoded),hash(flags));assert.deepEqual([positive,negative],[proof.new_positive,proof.new_negative]);
 }
 console.log(JSON.stringify({primary:k,status:proof.status,rounds:proof.waves.length,extra_inside:proof.new_positive,extra_outside:proof.new_negative}));
}
