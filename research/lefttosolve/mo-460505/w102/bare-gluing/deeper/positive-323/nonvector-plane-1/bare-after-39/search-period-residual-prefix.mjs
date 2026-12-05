import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {loadCombinedInputs,combinedPeriodicSearch} from './combined-periodic-search.mjs';
import {readPeriodCheckpoint} from './read-period-checkpoint.mjs';
import {deriveLocalSigns} from './verify-exact-period-tree.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [ledger,roster,manifest,parent,index,limit,output,prior]=process.argv.slice(2),i=Number(index),n=Number(limit),base=readPeriodCheckpoint(parent),old=prior?JSON.parse(readFileSync(prior)):null;
 if(!output||!Number.isSafeInteger(i)||!Number.isSafeInteger(n)||n<1||!base.pending[i])throw Error('Expected LEDGER ROSTER MANIFEST PARENT PREFIX_INDEX BUDGET OUTPUT [PRIOR]');
 const {e,m,hc,mask,clauses,hashes}=loadCombinedInputs(ledger,roster,manifest);if(m.period!==base.period)throw Error('Wrong period');
 const prefix=base.pending[i];if(old&&(old.frontier_index!==i||old.period!==m.period||old.status!=='PENDING'||JSON.stringify(old.hashes)!==JSON.stringify(hashes)||JSON.stringify(old.root_prefix)!==JSON.stringify(prefix)))throw Error('Wrong continuation');
 const init=old?old.pending:[prefix],ctx={A:e.A,original:e.orig,derive:deriveLocalSigns,probe:makeAmbientProbe(findAmbientObstruction,clauses.map(c=>c.witness.seed))};
 const z=combinedPeriodicSearch(ctx,m,mask,hc,clauses,{nodes:[],pending:init,candidates:[]},n).result;
 const result={...z,hashes,root_prefix:prefix,frontier_index:i,round:old?old.round+1:1,initial_pending:init,previous_nodes:old?old.previous_nodes+old.nodes.length:0,parent_frontier:parent.split('/').at(-1)};
 writeFileSync(output,JSON.stringify(result)+'\n');console.log(JSON.stringify({period:m.period,i,round:result.round,status:z.status,nodes:z.nodes.length,pending:z.pending.length}));
}
