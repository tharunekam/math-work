import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {inputs} from '../search-optional.mjs';
import {primaryPhysical} from './verify-primary-physical-third.mjs';
import {local153} from './signed-native-after-153.mjs';
import {auditDirect} from './verify-local-fourth.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');

export function indexedSignTrial(g,flags,primary,rows,verify) {
 const {N,F,rep,opp,add,sub}=g,known=g.D.slice();
 for(const[d,t]of primary)known[d]=known[opp[d]]=t;
 const affected=Array.from({length:N},()=>[]),points=[],stamp=new Int32Array(N);
 for(let f=0;f<F;f++){
  const P=[],seenAxes=new Set();
  for(let x=0;x<N;x++)if(flags[f*N+x]===1)P.push(x);
  for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){
   const x=P[i],y=P[j],d=rep[sub(x,y)],t=known[d];
   if(t>=0){if(flags[f*N+sub(t,add(x,y))]!==1)throw Error('Primary not closed under known signed joins');}
   else seenAxes.add(d);
  }
  for(const d of seenAxes)affected[d].push(f);points.push(P);
 }
 const families=new Map();
 for(const row of rows)for(const[d,t]of row.cells){
  const axes=t?[d,rep[add(d,t)],rep[sub(d,t)]].sort((a,b)=>a-b):[d];
  const key=N*axes[0]+t;
  if(axes.some(v=>known[v]>=0)){if(axes.some(v=>known[v]!==t))throw Error('Inconsistent already-fixed orbit');continue;}
  families.set(key,{d:axes[0],t,axes});
 }
 let serial=0,affectedPlanes=0,additionalJoins=0;const rejected=[],unclassified=[];
 for(const {d,t,axes} of [...families.values()].sort((a,b)=>a.d-b.d||a.t-b.t)){
  const T=known.slice(),extra=axes.map(a=>[a,t]);for(const a of axes)T[a]=T[opp[a]]=t;
  const targets=[...new Set(axes.flatMap(a=>affected[a]))].sort((a,b)=>a-b);
  let found=null;
  for(const f of targets){
   affectedPlanes++;serial++;const P=points[f].slice(),proof=new Map();
   for(const a of P)stamp[a]=serial;
   for(let i=1;i<P.length&&!found;i++)for(let j=0;j<i;j++){
    const x=P[j],y=P[i],axis=rep[sub(x,y)],sum=T[axis];if(sum<0)continue;
    const z=sub(sum,add(x,y));if(stamp[z]===serial)continue;
    stamp[z]=serial;proof.set(z,[x,y,axis,sum,z]);P.push(z);additionalJoins++;
    if(flags[f*N+z]===2||P.length===28){
     const negative=flags[f*N+z]===2,terminal=negative?[z]:P.slice(0,28),trace=[],used=new Set();
     function requirePoint(p){if(!proof.has(p)||used.has(p))return;used.add(p);const q=proof.get(p);requirePoint(q[0]);requirePoint(q[1]);trace.push(q);}
     terminal.forEach(requirePoint);
     const certificate={status:'excluded',fragment:f,reason:negative?'exterior':'capacity',terminal,trace};
     const joins=verify(g,flags,[primary,extra],certificate);
     found={d,t,axes,joins,certificate};break;
    }
   }
   if(found)break;
  }
  if(found)rejected.push(found);else unclassified.push([d,t]);
 }
 return {tested:families.size,physically_examined_fragment_orbit_pairs:affectedPlanes,new_point_steps:additionalJoins,rejected,unclassified};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [ref]=process.argv.slice(2),doc=read(ref),k=doc.primary,E=inputs(k),g={...E.G,F:3481,D:E.baseDefects},flags=primaryPhysical(k);
 assert.equal(sha(flags),doc.input_flags);const p=local153(k,g);
 const rows=p.bank.filter(r=>r.support===19);assert.equal(rows.length,doc.native19_rows);
 const actual=indexedSignTrial(g,flags,E.primary,rows,auditDirect);assert.deepEqual(actual,doc.census);
 console.log(JSON.stringify({primary:k,options:actual.tested,proved_impossible:actual.rejected.length,indeterminate:actual.unclassified.length}));
}
