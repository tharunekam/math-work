import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {loadCombinedInputs,combinedPeriodicSearch} from './combined-periodic-search.mjs';
import {independentHostDomain} from './verify-combined-periodic-tree.mjs';
import {readPeriodCheckpoint} from './read-period-checkpoint.mjs';
import {deriveLocalSigns} from './verify-exact-period-tree.mjs';
import {replayAmbientWitness} from './ambient-generation.mjs';
export function verifyResidual(A,orig,m,mask,hc,bank,t,derive,ambient,search){const z=search({A,original:orig,derive,probe:()=>({witnesses:[]})},m,mask,hc,bank,null,0),ob=new Set(t.initial_pending.map(p=>JSON.stringify(p))),summary={split:0,ambient:0,other:0,positive:0};for(const [path,k,d,vs] of t.nodes){if(!ob.delete(JSON.stringify(path)))throw Error('invalid residual search ordering');const r=z.replay(path,true);if(k==='SPLIT'){if(r.dead)throw Error('split on inconsistent branch');const xs=r.domains.get(d)||[];if(xs.length!==vs.length||new Set(vs).size!==vs.length||xs.some(v=>!vs.includes(v)))throw Error('omitted child');for(const v of vs)ob.add(JSON.stringify([...path,[d,v]]));summary.split++;}else if(k==='EXCLUDED'){if(d[0]==='ambient hull'){if(r.dead)throw Error('unexpected prior failure');ambient(A,r.fixed,d[1]);summary.ambient++;}else{if(!r.dead)throw Error('unsupported exclusion');summary.other++;}}else if(k==='OPEN'){if(r.dead)throw Error('false open');summary.positive++;}else throw Error('unknown node');}if(t.pending.length!==ob.size||t.pending.some(p=>!ob.has(JSON.stringify(p))))throw Error('invalid remaining prefix set');return {...summary,pending:ob.size};}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [ledger,roster,manifest,parent,index,...waves]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p)),i=Number(index),base=readPeriodCheckpoint(parent),x=loadCombinedInputs(ledger,roster,manifest),{e,m,mask,clauses}=x,hc=independentHostDomain(e.A,e.orig,m,read(roster));
 if(!base.pending[i]||base.period!==m.period||!waves.length)throw Error('Wrong residual identity');let pending=[base.pending[i]],n=0;const checks=[];
 for(const [j,file] of waves.entries()){const r=read(file);if(r.period!==m.period||r.round!==j+1||r.previous_nodes!==n||r.frontier_index!==i||JSON.stringify(r.initial_pending)!==JSON.stringify(pending)||JSON.stringify(r.hashes)!==JSON.stringify(x.hashes))throw Error('Overlapping or missing wave');checks.push(verifyResidual(e.A,e.orig,m,mask,hc,clauses,r,deriveLocalSigns,replayAmbientWitness,combinedPeriodicSearch));n+=r.nodes.length;pending=r.pending;}
 console.log(JSON.stringify({period:m.period,frontier_index:i,nodes:n,remaining:pending.length,checks}));
}
