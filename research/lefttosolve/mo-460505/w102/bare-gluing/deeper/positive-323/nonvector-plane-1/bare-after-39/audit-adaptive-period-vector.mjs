import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
import {buildPeriodicHostCSP} from './adaptive-period-vector-solver.mjs';
export function verifyHostClauses(A,initial,clauses){
  const N=2187,{plus,minus,axis,rep,neg}=A;let joins=0;
  for(const r of clauses){
    const D=new Map(initial),mask=new Set();for(const l of r.cells){
      if(mask.has(l))throw Error('duplicate assumed signed orbit');mask.add(l);
      const d=Math.floor(l/N),t=l%N,axes=[d,rep[plus(d,t)],rep[minus(d,t)]];
      if(!d||d!==Math.min(...axes)||t===d||t===neg[d])throw Error('malformed hypothetical orbit');
      for(const u of axes){if(D.has(u)&&D.get(u)!==t)throw Error('incompatible literals');D.set(u,t);}
    }
    const witness=r.witness,seen=new Set(witness.seed);if(seen.size!==3||witness.seed.length!==3||witness.reason!=='above-27')throw Error('wrong root');
    for(const [a,b,d,t,z] of witness.joins){
      if(!seen.has(a)||!seen.has(b)||a===b||axis(a,b)!==d||D.get(d)!==t||minus(t,plus(a,b))!==z||seen.has(z))throw Error('bad ambient deduction');
      seen.add(z);joins++;
    }
    if(seen.size!==28||witness.points.length!==28||witness.points.some(x=>!seen.has(x)))throw Error('no 28-point overflow');
  }
  return {clauses:clauses.length,joins};
}
export function auditHostBranches(A,original,model,hc,record,verify){
  const totals=verify(A,original,record.learned),remaining=new Set(['[]']),pruned=new Set(),tally={splits:0,negative:0,open:0,redundant:0};
  function propagation(path){
    const banned=new Set();for(let n=0;n<1000;n++){
      const r=hc.propagate(path,[...banned]);if(r.dead)return {dead:true};
      const F=new Set(r.fixed);F.add(2187*model.period);let change=false;
      for(const c of record.learned){
        const zero=c.cells.filter(x=>!F.has(x));if(!zero.length)return {dead:true};
        if(zero.length===1&&!banned.has(zero[0])){banned.add(zero[0]);change=true;}
      }
      if(!change)return {dead:false,absent:new Set(r.absent),F};
    }
    throw Error('unstable closure');
  }
  for(const [path,type,d,options] of record.nodes){
    const key=JSON.stringify(path);
    if(!remaining.delete(key))throw Error('unreachable or repeated checkpoint node');
    const redundant=pruned.has(key),r=redundant?{dead:true}:propagation(path);
    if(redundant)tally.redundant++;
    if(type==='SPLIT'){
      if(new Set(options).size!==options.length)throw Error('repeated option');
      if(!r.dead){
        const possible=hc.row.filter(row=>row.axes.includes(d)&&!r.absent.has(row.l));
        for(const s of possible)if(!options.includes(s.l))throw Error('choice omitted from historical signed split');
      }
      for(const t of options){const k=JSON.stringify([...path,t]);remaining.add(k);if(r.dead)pruned.add(k);}
      tally.splits++;
    }else if(type==='EXCLUDED'){if(!r.dead)throw Error('conditional branch remains open');tally.negative++;}
    else if(type==='OPEN'){tally.open++;}
    else throw Error('unknown record type');
  }
  const declared=new Set(record.pending.map(p=>JSON.stringify(p)));
  if(declared.size!==remaining.size||[...declared].some(x=>!remaining.has(x)))throw Error('frontier coverage mismatch');
  return {...totals,...tally,pending:remaining.size,fully_excluded:!remaining.size&&!tally.open};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const read=p=>JSON.parse(readFileSync(p)),[roster,tree]=process.argv.slice(2),r=read(roster),s=read(tree),e=literalSpecimen323(),m=e.models.find(x=>x.period===r.period);
 if(!m||s.period!==m.period)throw Error('Wrong case');const hc=buildPeriodicHostCSP(e.A,e.orig,m,r);
 console.log(JSON.stringify(auditHostBranches(e.A,e.orig,m,hc,s,verifyHostClauses)));
}
