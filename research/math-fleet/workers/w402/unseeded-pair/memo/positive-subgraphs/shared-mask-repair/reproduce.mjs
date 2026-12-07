import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {repairMask} from './repair.mjs';
import {fileURLToPath} from 'node:url';
import {dirname,resolve} from 'node:path';
const here=dirname(fileURLToPath(import.meta.url));
const worker=resolve(here,'../../../..');
const hash=s=>createHash('sha256').update(s).digest('hex');
for(const row of JSON.parse(readFileSync(resolve(here,'sources.json'),'utf8'))){
  const prior=readFileSync(resolve(worker,row.basis_path),'utf8');
  if(hash(prior)!==row.basis_sha256)throw Error('Original source anchor '+row.name);
  const actual=repairMask(prior);
  if(actual!==readFileSync(resolve(worker,row.path),'utf8')||hash(actual)!==row.sha256||Buffer.byteLength(actual)!==row.bytes)throw Error('Reproduction differs '+row.name);
  const declaration=actual.split('\n').filter(l=>l.startsWith('theorem OMA.solution'));
  if(JSON.stringify(declaration)!==JSON.stringify(row.statement)||row.bytes>524288||/\b(?:sorry|admit|axiom|native_decide)\b/.test(actual))throw Error('Registered signature or policy '+row.name);
  console.log(row.name,row.bytes,row.sha256);
}
