import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare,propagatePoint} from './screen-bare-p1.mjs';
import {translatedFragmentScreen} from '../conditional-39/native-host-check/marked-62/translated-fragment-screen.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function signedPlaneFrontier(ctx,root,prior,limit){
 const {A,initial,absolute,allowed,glue,propagate,clauses,probe}=ctx;
 const {plus,minus,axis,rep,neg}=A,N=2187,flags=Uint8Array.from(allowed,x=>x?0:2);
 const orbit=(d,t)=>[d,rep[plus(d,t)],rep[minus(d,t)]];
 function assign(D,d,t){for(const e of orbit(d,t)){if(D.has(e)&&D.get(e)!==t)throw Error('Conflicting signed branch');D.set(e,t);}}
 function choose(R,D){
  const inside=new Uint8Array(N),rows=new Map(),counts=new Uint8Array(N),long=new Set();
  for(const [e,t] of D)if(t){long.add(e);long.add(rep[t]);}
  for(const x of R)inside[x]=1;
  for(let i=1;i<R.length;i++)for(let j=0;j<i;j++){
   const d=axis(R[i],R[j]);if(!rows.has(d))rows.set(d,[]);rows.get(d).push(plus(R[i],R[j]));counts[d]++;
  }
  if(counts.some(c=>c>3))return {end:'overfull-difference'};
  const possible=[],capacity=27-R.length;
  for(let z=0;z<N;z++)if(allowed[z]){
   if(inside[z]){possible.push(z);continue;}
   if(!capacity)continue;
   let ok=true;const touched=[];
   for(const p of R){const e=axis(z,p);touched.push(e);if(++counts[e]>3){ok=false;break;}}
   for(const e of touched)counts[e]--;if(ok)possible.push(z);
  }
  const admissible=new Set(possible);
  const tests=[...rows].filter(([d])=>!D.has(d)).sort((a,b)=>b[1].length-a[1].length||a[0]-b[0]);
  let best=null;
  for(const [d,pairs] of tests){
   const opts=[];
   for(const z of possible){
    const t=plus(pairs[0],z);if(t===d||t===neg[d]||(!t&&long.has(d))||(t&&D.get(rep[t])===0))continue;
    const es=[...new Set(orbit(d,t))];let ok=true;const newPts=new Set();
    for(const e of es){
     const k=e*N+t;if((D.has(e)&&D.get(e)!==t)||((absolute[k>>3]>>(k&7))&1)){ok=false;break;}
     for(const sum of rows.get(e)||[]){
      const third=minus(t,sum);if(!admissible.has(third)){ok=false;break;}if(!inside[third])newPts.add(third);
     }if(!ok)break;
    }
    if(!ok||newPts.size>capacity)continue;
    const added=[],delta=[];
    for(const x of newPts){
     for(const p of [...R,...added]){const e=axis(x,p);delta.push(e);if(++counts[e]>3){ok=false;break;}}
     if(!ok)break;added.push(x);
    }
    for(const e of delta)counts[e]--;
    if(ok){opts.push(t);if(best&&opts.length>=best.options.length)break;}
   }
   if(!best||opts.length<best.options.length)best={axis:d,options:opts.sort((a,b)=>a-b)};
   if(!best.options.length)break;
  }
  if(best)return best;
  if(R.length!==27)return {end:'proper-closed-noncollinear',points:[...R]};
  return {end:'complete-internal-pair-table',points:[...R].sort((a,b)=>a-b),signs:[...D].sort((a,b)=>a[0]-b[0])};
 }
 const pending=prior?prior.map(p=>p.map(q=>q.slice())):[[]],nodes=[];
 while(pending.length&&nodes.length<limit){
  const path=pending.pop(),D=new Map(initial);for(const [d,t] of [...root.signs,...path])assign(D,d,t);
  const q=propagate(null,root.points,flags,absolute,D,glue,A,()=>false);
  for(const [d,t] of q.signSteps)assign(D,d,t);
  if(q.terminal){nodes.push({path,size:q.points.length,end:q.terminal});continue;}
  const lits=new Set([...D].map(([d,t])=>N*Math.min(...orbit(d,t))+t));
  const bad=clauses.find(c=>c.cells.every(k=>lits.has(k)));
  if(bad){nodes.push({path,size:q.points.length,end:['verified-ambient-clause',bad.cells]});continue;}
  const badAmbient=probe(A,[...D],1).witnesses[0];if(badAmbient){nodes.push({path,size:q.points.length,end:['ambient-overflow',badAmbient]});continue;}
  const b=choose(q.points,D);
  nodes.push({path,size:q.points.length,...b});
  if(b.options)for(let i=b.options.length-1;i>=0;i--)pending.push([...path,[b.axis,b.options[i]]]);
 }
 return {initial_pending:prior||[[]],nodes,pending};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [domain,grids,total,manifest,previous,budget,out,projectedPath]=process.argv.slice(2);
 const read=p=>JSON.parse(readFileSync(p)),hash=x=>createHash('sha256').update(x).digest('hex');
 const limit=Number(budget),t=Number(total);
 if(!out||!Number.isSafeInteger(limit)||limit<1)throw Error('Expected DOMAIN GRID_FILE TOTAL CLAUSE_MANIFEST PRIOR_OR_DASH NODE_LIMIT OUTPUT');
 const c=prepare(),l=read(domain),g=read(grids),block=g.results.find(b=>b.checked.some(r=>r.t===t&&!r.terminal));
 if(l.seed!==g.seed||!block)throw Error('Invalid signed grid branch');const trial=block.checked.find(r=>r.t===t);
 const raw=inflateSync(Buffer.from(l.zlib,'base64'));if(hash(raw)!==l.sha256)throw Error('Optional domain mismatch');
 const allowed=new Uint8Array(2187);for(const [x,,end]of JSON.parse(raw))if(!end)allowed[x]=1;for(const x of l.required)allowed[x]=1;
 const maskPath='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json';
 const absolute=inflateSync(Buffer.from(read(maskPath).bitmask_zlib_base64,'base64'));if(hash(absolute)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Signed cell ledger mismatch');
 const mf=read(manifest),clauses=mf.blocks.flatMap(b=>read(join(dirname(manifest),b.path)).rows);if(hash(JSON.stringify(clauses))!==mf.canonical_sha256)throw Error('Clause bank mismatch');
 const provenance={sample:323,seed:l.seed,signed_total:t,grid_direction:block.grid.direction,grid_sha256:hash(readFileSync(grids)),domain_sha256:l.sha256,bank_sha256:mf.canonical_sha256};
 let projector_sha256=null;
 if(projectedPath){
  const p=read(projectedPath);if(JSON.stringify(p.provenance)!==JSON.stringify(provenance)||p.required.join()!==trial.points.join())throw Error('Projector belongs to another physical grid');
  projector_sha256=hash(readFileSync(projectedPath));
  for(const [x,reason]of p.results)if(reason)allowed[x]=0;
 }
 const prev=previous==='-'?null:read(previous);if(prev&&(JSON.stringify(prev.provenance)!==JSON.stringify(provenance)||prev.projector_sha256&&prev.projector_sha256!==projector_sha256))throw Error('Checkpoint belongs to a different signed case or dataset');
 const root={points:trial.points,signs:[[block.grid.direction,t],...trial.signed_steps.map(([d,t])=>[d,t])]};
 const probe=makeAmbientProbe(findAmbientObstruction,clauses.map(r=>r.witness.seed));
 const result=signedPlaneFrontier({A:c.A,initial:c.initial,absolute,allowed,glue:translatedFragmentScreen(c.fragments,c.physical),propagate:propagatePoint,clauses,probe},root,prev?.pending??null,limit);
 writeFileSync(out,JSON.stringify({provenance,projector_sha256,...result})+'\n');
}
