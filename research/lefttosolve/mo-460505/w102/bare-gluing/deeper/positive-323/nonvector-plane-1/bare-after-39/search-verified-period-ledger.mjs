import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {periodExactSearch} from './exact-period-ambient-search.mjs';
import {verifySingletons} from './verify-singleton-period.mjs';
import {deriveLocalSigns,verifyExactTree} from './verify-exact-period-tree.mjs';
import {verifyFullPlaneTrace} from './verify-full-plane-intersections.mjs';
import {closeWithFullPlanes} from './propagate-full-plane-intersections.mjs';
import {findAmbientObstruction,replayAmbientWitness} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
export function maskFromLedger(A,orig,model,first,mask,z,verify,derive,replay,glue) {
  const checked=verify(A,orig,model,first,mask,z,derive,replay,glue);
  if(checked.root_excluded)throw Error('period already excluded');
  const active=mask.slice();for(const {axes,t} of z.records)for(const d of axes){const k=d*2187+t;active[k>>3]|=1<<(k&7);}
  return active;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [census,ledger,n,out,prev]=process.argv.slice(2),read=p=>JSON.parse(readFileSync(p)),c=prepare(),l=read(ledger),budget=Number(n),base=Buffer.from(c.absolute);
 const model=read(census).survivors.find(r=>r.period===l.period),reference=createHash('sha256').update(readFileSync(ledger)).digest('hex');
 if(!model||!Number.isSafeInteger(budget)||budget<1||!out)throw Error('Expected CENSUS VERIFIED_SINGLETON_LEDGER NODE_BUDGET OUTPUT [PRIOR]');
 for(const d of [148,1266,1297]){const k=d*2187+1834;base[k>>3]|=1<<(k&7);}
 const mask=maskFromLedger(c.A,c.initial,model,c.fragments[0][1],base,l,verifySingletons,deriveLocalSigns,replayAmbientWitness,verifyFullPlaneTrace);
 const previous=prev?read(prev):null;if(previous&&(previous.period!==model.period||previous.ledger_sha256!==reference))throw Error('Wrong frontier');
 const old=[...l.records.map(r=>r.dead),...(previous?.nodes||[]).filter(r=>r[1]==='EXCLUDED').map(r=>r[2])].filter(r=>r[0]==='ambient-hull').map(r=>r[1].seed);
 const z=periodExactSearch(c.A,c.initial,model,mask,c.fragments[0][1],{budget,previous,quick:makeAmbientProbe(findAmbientObstruction,old),full:process.env.FULL_GLUING==='1'?closeWithFullPlanes:null});
 z.ledger_sha256=reference;z.replay=verifyExactTree(c.A,c.initial,model,c.fragments[0][1],mask,z,deriveLocalSigns,replayAmbientWitness,verifyFullPlaneTrace);
 writeFileSync(out,JSON.stringify(z)+'\n');console.log(JSON.stringify(z.replay));
}
