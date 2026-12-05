import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {deriveLocalSigns} from './verify-exact-period-tree.mjs';
import {replayAmbientWitness} from './ambient-generation.mjs';
import {verifyFullPlaneTrace} from './verify-full-plane-intersections.mjs';
export function verifySingletons(A,orig,model,first,absolute,ledger,derive,checkBare,checkPlane){
  const mask=absolute.slice(),counts={},seen=new Set();
  function discharge(path,dead){
    const s=derive(A,model.points,orig,[[model.period,0],...path],mask);
    if(dead[0]==='ambient-hull'){if(s.dead)throw Error('mismatched ambient leaf');checkBare(A,[...s.D],dead[1]);}
    else if(dead[0]==='ambient-plane-intersection'){if(s.dead)throw Error('mismatched geometric leaf');checkPlane(A,[...s.D],[first,model.points],mask,dead[1]);}
    else if(!s.dead)throw Error('local contradiction did not replay');
    counts[dead[0]]=(counts[dead[0]]||0)+1;
  }
  let cells=0;
  for(const {t,axes,dead} of ledger.records){
    const d=axes[0],actual=[...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])].sort((a,b)=>a-b);
    if(actual.join()!==axes.join()||seen.has(d+','+t))throw Error('invalid orbit identity');seen.add(d+','+t);
    discharge([[d,t]],dead);
    for(const e of axes){const k=e*2187+t;if(mask[k>>3]&(1<<(k&7)))throw Error('duplicate cell');mask[k>>3]|=1<<(k&7);cells++;}
  }
  if(ledger.terminal)discharge([],ledger.terminal);
  return {period:model.period,conditional_forbidden_orbits:ledger.records.length,conditional_forbidden_cells:cells,discharges:counts,
    root_excluded:!!ledger.terminal,root_terminal:ledger.terminal?.[0]||null};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [census,ledger]=process.argv.slice(2),c=prepare(),r=JSON.parse(readFileSync(ledger)),mask=Buffer.from(c.absolute);
 const m=JSON.parse(readFileSync(census)).survivors.find(p=>p.period===r.period);
 for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
 console.log(JSON.stringify(verifySingletons(c.A,c.initial,m,c.fragments[0][1],mask,r,deriveLocalSigns,replayAmbientWitness,verifyFullPlaneTrace)));
}
