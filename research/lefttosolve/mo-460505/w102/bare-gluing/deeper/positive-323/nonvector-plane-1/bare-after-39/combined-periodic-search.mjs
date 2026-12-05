import {readFileSync,writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
import {buildPeriodicHostCSP} from './adaptive-period-vector-solver.mjs';
import {verifyHostClauses} from './audit-adaptive-period-vector.mjs';
import {deriveLocalSigns} from './verify-exact-period-tree.mjs';
import {verifySingletons} from './verify-singleton-period.mjs';
import {verifyFullPlaneTrace} from './verify-full-plane-intersections.mjs';
import {replayAmbientWitness,findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function periodicJoinedMask(A,orig,model,ledger,inMask,additional,roster,review,derive,check,geometric,first){
 const assessed=review(A,orig,model,first,inMask,ledger,derive,check,geometric);if(assessed.root_excluded)throw Error('case already discharged by unary ledger');
 const m=additional.slice();for(const r of ledger.records)for(const d of r.axes){const k=d*2187+r.t;m[k>>3]|=1<<(k&7);}
 const potential=new Set(roster.signed_cells||roster.model_cells),domain=new Set();
 for(let i=1;i<27;i++)for(let j=0;j<i;j++){const d=A.axis(model.points[i],model.points[j]);if(d!==model.period)domain.add(d);}
 for(const d of domain)for(let t=0;t<2187;t++){const k=2187*d+t;if(!potential.has(k))m[k>>3]|=1<<(k&7);}
 return m;
}
export function combinedPeriodicSearch(ctx,model,baseMask,hc,clauses,prior,budget){
 const {A,original,derive,probe}=ctx,N=2187,root=model.period;
 const rows=hc.row,by=new Map(rows.map(r=>[r.l,r])),footprint=new Set([...hc.labels,root*N]);
 const liveClauses=clauses.filter(c=>c.cells.every(l=>footprint.has(l)));
 function mark(mask,row){let any=false;for(const d of row.axes){const k=d*N+row.t,b=1<<(k&7);if(!(mask[k>>3]&b)){mask[k>>3]|=b;any=true;}}return any;}
 const nativeBaseAbsent=rows.filter(r=>r.axes.some(d=>{const k=d*N+r.t;return baseMask[k>>3]>>(k&7)&1;})).map(r=>r.l);
 function replay(path,external=false){
   const mask=baseMask.slice(),ban=new Set(nativeBaseAbsent),forced=new Set(),explicit=[[root,0],...path];
   let state=null,csp=null;
   for(let iter=0;iter<2*rows.length+2;iter++){
     state=derive(A,model.points,original,explicit,mask);if(state.dead)return {dead:['local pair domain']};
     const selected=new Set();for(const [d,t] of state.D)if(t){const l=N*Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])+t;if(footprint.has(l))selected.add(l);}
     csp=hc.propagate([...selected],[...ban]);if(csp.dead)return {dead:['vector host domain',csp.dead]};
     const active=new Set(csp.fixed);active.add(root*N);let change=false;
     function forbid(l){if(active.has(l))return false;if(ban.has(l))return true;ban.add(l);const r=by.get(l);if(r)mark(mask,r);change=true;return true;}
     for(const l of csp.absent)if(!forbid(l))throw Error('inconsistent host solver');
     for(const l of csp.fixed)if(!selected.has(l)&&!forced.has(l)){forced.add(l);const r=by.get(l);explicit.push([r.d,r.t]);change=true;}
     for(const c of liveClauses){
       const left=c.cells.filter(l=>!active.has(l));
       if(!left.length)return {dead:['archived ambient clause',c.cells]};
       if(left.length===1&&!forbid(left[0]))return {dead:['archived ambient clause',c.cells]};
     }
     if(change)continue;
     const D=[...state.D];let best=null,bScore=-1;
     const weights=new Map();for(const c of liveClauses){
       if(c.cells.some(l=>ban.has(l)))continue;const open=c.cells.filter(l=>!active.has(l));if(open.length>5)continue;
       for(const l of open)weights.set(l,(weights.get(l)||0)+2**(5-open.length));
     }
     for(const [d,opts] of state.domains)if(opts.length>1){
       const score=opts.reduce((a,t)=>a+(weights.get(N*Math.min(d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)])+t)||0),0);
       if(!best||opts.length<best[1].length||opts.length===best[1].length&&score>bScore){best=[d,opts];bScore=score;}
     }
     if(external)return {fixed:D,best,domains:state.domains};
     const h=probe(A,D,1);if(h.witnesses.length)return {dead:['ambient hull',h.witnesses[0]]};
     return {fixed:D,best};
   }
   throw Error('unstable vector/physical propagation');
 }
 const z=prior?{nodes:prior.nodes.slice(),pending:prior.pending.slice(),candidates:prior.candidates.slice()}:{nodes:[],pending:[[]],candidates:[]};
 for(let i=0;i<budget&&z.pending.length;i++){
   const path=z.pending.pop(),q=replay(path);
   if(q.dead)z.nodes.push([path,'EXCLUDED',q.dead]);
   else if(q.best){const [d,opts]=q.best;z.nodes.push([path,'SPLIT',d,opts]);for(let j=opts.length-1;j>=0;j--)z.pending.push([...path,[d,opts[j]]]);}
   else{z.nodes.push([path,'OPEN']);z.candidates.push({path,signs:q.fixed});}
 }
 return {result:{period:root,...z,status:z.pending.length?'PENDING':z.candidates.length?'OPEN':'EXCLUDED'},replay};
}
export function loadCombinedInputs(ledgerPath,rosterPath,manifestPath){
 const read=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex'),e=literalSpecimen323(),c=prepare(),r=read(rosterPath),l=read(ledgerPath),m=e.models.find(x=>x.period===r.period),mf=read(manifestPath);
 if(!m||r.period!==l.period||sha(JSON.stringify(r.hosts))!==r.all_host_sha256)throw Error('Wrong host roster or ledger');
 const clauses=mf.blocks.flatMap(b=>{const q=read(join(dirname(manifestPath),b.path));if(b.start!==q.start||b.length!==q.rows.length||sha(JSON.stringify(q.rows))!==b.sha256)throw Error('Wrong clause shard');return q.rows;});
 if(sha(JSON.stringify(clauses))!==mf.canonical_sha256)throw Error('Wrong clause bank');verifyHostClauses(e.A,e.orig,clauses);
 const baseline=Buffer.from(c.absolute);for(const d of [148,1266,1297]){const k=d*2187+1834;baseline[k>>3]|=1<<(k&7);}
 const later=inflateSync(Buffer.from(read('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/absolute-signed-635483-native-rechecked.json').bitmask_zlib_base64,'base64'));
 if(sha(baseline)!=='370956d79fcb8c30f7c86964c9bd7480db8d1466f1de5eea9223f119a24f04ea'||sha(later)!=='25844c402366d5525b036863500e6b0c738f8dbc83e12b1f1ae90c6715813048')throw Error('Wrong absolute masks');
 const mask=periodicJoinedMask(e.A,e.orig,m,l,baseline,later,r,verifySingletons,deriveLocalSigns,replayAmbientWitness,verifyFullPlaneTrace,e.first),hc=buildPeriodicHostCSP(e.A,e.orig,m,r);
 return {e,m,hc,mask,clauses,hashes:{roster:r.all_host_sha256,clauses:mf.canonical_sha256,joined_mask:sha(mask),ledger:sha(readFileSync(ledgerPath))}};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [ledger,roster,manifest,limit,out,prev]=process.argv.slice(2),budget=Number(limit);if(!out||!Number.isSafeInteger(budget)||budget<1)throw Error('Expected LEDGER ROSTER CLAUSE_MANIFEST BUDGET OUTPUT [PRIOR]');
 const {e,m,hc,mask,clauses,hashes}=loadCombinedInputs(ledger,roster,manifest),prior=prev?JSON.parse(readFileSync(prev)):null;
 if(prior&&JSON.stringify(prior.hashes)!==JSON.stringify(hashes))throw Error('Conflicting continuation');
 const probe=makeAmbientProbe(findAmbientObstruction,clauses.map(c=>c.witness.seed)),ctx={A:e.A,original:e.orig,derive:deriveLocalSigns,probe};
 const result=combinedPeriodicSearch(ctx,m,mask,hc,clauses,prior,budget).result;result.hashes=hashes;writeFileSync(out,JSON.stringify(result)+'\n');
 console.log(JSON.stringify({period:m.period,nodes:result.nodes.length,pending:result.pending.length,open:result.candidates.length,status:result.status}));
}
