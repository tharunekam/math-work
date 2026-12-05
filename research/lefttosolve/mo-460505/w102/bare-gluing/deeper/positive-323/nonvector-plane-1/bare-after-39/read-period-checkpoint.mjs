import {readFileSync} from 'node:fs';
import {dirname,basename,join} from 'node:path';
import {pathToFileURL} from 'node:url';
export function expandCheckpoint(start,read){
 const seen=new Set();function expand(name){
  if(!/^[A-Za-z0-9-]+\.json$/.test(name)||seen.has(name))throw Error('Invalid checkpoint name or cycle');seen.add(name);
  const r=read(name);if(!r.increment_only)return r;
  const prior=expand(r.prior);if(prior.nodes.length!==r.prior_nodes||prior.period!==r.period||JSON.stringify(prior.hashes)!==JSON.stringify(r.hashes))throw Error('Wrong search ancestry');
  const {increment_only,prior:parent,prior_nodes,...out}=r;return {...out,nodes:[...prior.nodes,...r.nodes]};
 }return expand(start);
}
export function readPeriodCheckpoint(path){return expandCheckpoint(basename(path),n=>JSON.parse(readFileSync(join(dirname(path),n))));}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const r=readPeriodCheckpoint(process.argv[2]);console.log(JSON.stringify({period:r.period,nodes:r.nodes.length,pending:r.pending.length,status:r.status}));}
