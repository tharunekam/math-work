import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
import {ambientStart} from '../../ambient-pencils/verify-ambient.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');

export function signedHornPlan(g,K,flags,extraExteriors){
 const {N,F}=g,V=N*F,head=new Int32Array(V).fill(-1),next=new Int32Array(V),positive=Array.from({length:F},()=>[]);
 for(let i=V-1;i>=0;i--){const c=K[i];if(c>=V)throw Error('Invalid incidence label');next[i]=head[c];head[c]=i;if(flags[i]===1)positive[Math.floor(i/N)].push(i%N);}
 for(const P of positive)P.reverse();const more=new Set(extraExteriors);
 for(const i of more)if(flags[i])throw Error('Expected a new exterior');return {g,K,flags,head,next,positive,more};
}

export function signedHornClosure(ctx,first,second){
 const {g,K,flags,head,next,positive,more}=ctx,{N,F,sub,add,opp,rep}=g;
 const lines=g.D.slice();for(const [d,t] of [...first,...second]){if(lines[d]>=0&&lines[d]!==t)throw Error('Conflicting fixed signed data');lines[d]=lines[opp[d]]=t;}
 const members=positive.map(a=>a.slice()),derivation=new Map(),queue=Array.from({length:F},(_,i)=>i),enqueued=new Uint8Array(F).fill(1),checked=new Uint16Array(F),present=j=>flags[j]===1||derivation.has(j);let error=null;
 function record(f,x,y,z,t){const source=f*N+z;if(present(source))return;
  derivation.set(source,['join',f,x,y,t,z]);if(flags[source]===2||more.has(source)){error=['exterior',source];return;}
  for(let u=head[K[source]];u>=0;u=next[u]){if(u!==source&&present(u))continue;if(u!==source)derivation.set(u,['equal',source,u]);if(flags[u]===2||more.has(u)){error=['exterior',u];return;}
   const h=Math.floor(u/N),v=u%N;members[h].push(v);
   if(members[h].length>27){error=['capacity',h,...members[h].slice(0,28)];return;}
   if(!enqueued[h]){enqueued[h]=1;queue.push(h);}
  }
 }
 for(let q=0;q<queue.length&&!error;q++){const f=queue[q],P=members[f];enqueued[f]=0;
  for(let i=checked[f];i<P.length&&!error;i++)for(let j=0;j<i&&!error;j++){const x=P[j],y=P[i],d=rep[sub(x,y)],t=lines[d];if(t>=0)record(f,x,y,sub(t,add(x,y)),t);}checked[f]=P.length;
 }
 if(!error)return {status:'saturated',new_members:derivation.size,marked:members[2].slice().sort((a,b)=>a-b)};
 const trace=[],seen=new Set();function prove(i){if(flags[i]===1||seen.has(i))return;seen.add(i);const a=derivation.get(i);if(!a)throw Error('Missing derivation');if(a[0]==='equal')prove(a[1]);else{prove(a[1]*N+a[2]);prove(a[1]*N+a[3]);}trace.push(a);}
 if(error[0]==='exterior')prove(error[1]);else for(const v of error.slice(2))prove(error[1]*N+v);
 return {status:'excluded',contradiction:error,trace};
}

export function auditHorn(ctx,first,second,record){
 const {g,K,flags,more}=ctx,{N,add,sub,rep,opp}=g;if(record.status!=='excluded')throw Error('Positive impossibility certificate required');
 const table=g.D.slice(),checked=new Set(),inside=j=>flags[j]===1||checked.has(j);for(const [d,t] of [...first,...second])table[d]=table[opp[d]]=t;
 for(const row of record.trace){if(row[0]==='equal'){const [,i,j]=row;if(!inside(i)||K[i]!==K[j])throw Error('Unproved equality');checked.add(j);}
  else if(row[0]==='join'){const [,f,x,y,t,z]=row;if(x===y||!inside(f*N+x)||!inside(f*N+y)||table[rep[sub(x,y)]]!==t||add(z,add(x,y))!==t)throw Error('Unproved directed join');checked.add(f*N+z);}
  else throw Error('Unknown rule');}
 const e=record.contradiction;if(e[0]==='exterior'){if(!inside(e[1])||!(flags[e[1]]===2||more.has(e[1])))throw Error('Unknown exterior');}
 else if(e[0]==='capacity'){const a=e.slice(2);if(a.length!==28||new Set(a).size!==28||a.some(x=>!inside(e[1]*N+x)))throw Error('Capacity witness failed');}else throw Error('Unknown terminal');
 return {steps:record.trace.length,kind:e[0]};
}

function decodePhysical(summary){const raw=Buffer.from(summary.ordered_new_exteriors_base64,'base64'),a=[];let n=0,s=1,prev=-1;
 for(const t of raw){n+=(t&127)*s;if(t&128){s*=128;continue;}prev+=n+1;a.push(prev);n=0;s=1;}if(s!==1||a.length!==summary.physical_exteriors)throw Error('Incorrect physical membership ledger');return a;}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [directory,which]=process.argv.slice(2),k=Number(which);
 if(!directory||![1660,1664].includes(k))throw Error('Usage: node fixed-signed-horn.mjs INPUT_DIRECTORY 1660|1664');
 const {g,E,state}=ambientStart(directory,k),rows=read('../../primary-'+k+'-native-35.json').cases,
 rec=read('native-fixed-horn-'+k+'.json'),expansion=read('primary-'+k+'-physical.json').result,
 ctx=signedHornPlan(g,state.K,state.flags,decodePhysical(expansion));
 assert.equal(hash(state.flags),rec.prior_physical);
 assert.equal(hash(new Uint8Array(state.K.buffer)),rec.prior_classes);
 assert.deepEqual(rec.results.map(row=>row[0]),rec.eligible);
 const hits=[];
 for(const [i,evidence] of rec.results){
  assert.equal(rows[i].outcome,'retained');
  const found=signedHornClosure(ctx,E.primary,rows[i].cells);
  if(found.status==='excluded'){found.direct_check=auditHorn(ctx,E.primary,rows[i].cells,found);hits.push(i);}
  assert.deepEqual(found,evidence);
 }
 console.log(JSON.stringify({primary:k,screened:rec.eligible.length,excluded:hits}));
}
