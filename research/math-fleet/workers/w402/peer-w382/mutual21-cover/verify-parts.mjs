import {readFileSync, writeFileSync, mkdirSync} from 'node:fs';
import {resolve, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';

const [physical, partDir, output, targetInput] = process.argv.slice(2);
const target = Number(targetInput);
if (!Number.isSafeInteger(target) || target < 2) throw Error('invalid target');
const sha = b => createHash('sha256').update(b).digest('hex');
const domainId = '881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a';
if (sha(readFileSync(physical)) !== domainId) throw Error('physical input digest');
const prefixColumns = [306,333,6];
const pathKey = path => path.map(([c,v]) => c + ':' + v).join(',');
const head = {target,domain_sha256:domainId,
  domain_commit:'df63115c71d2ac321c8344ed6453858305cd956d',
  domain_path:'research/math-fleet/workers/w382/boundary/crossing-residuals21.tsv',
  column_order:'increasing step, then increasing start, both zero-based physical interval indices',
  tree:{}};
const parts = [];
function attach(prefix) {
  const key = pathKey(prefix);
  if (prefix.length < prefixColumns.length) {
    const c = prefixColumns[prefix.length];
    head.tree[key] = {split:c};
    attach([...prefix,[c,0]]);
    attach([...prefix,[c,1]]);
    return;
  }
  const index = prefix.reduce((a,[,bit]) => 2*a+bit,0);
  const name = 'part' + String(index).padStart(2,'0') + '.json';
  const raw = readFileSync(join(partDir,name));
  const part = JSON.parse(raw);
  if (part.target !== target || JSON.stringify(part.prefix) !== JSON.stringify(prefix) ||
      !Object.hasOwn(part.tree,key)) throw Error('wrong subtree: ' + name);
  for (const [p,node] of Object.entries(part.tree)) {
    if ((p!==key && !p.startsWith(key+',')) || Object.hasOwn(head.tree,p)) throw Error('subtree collision: '+p);
    head.tree[p] = node;
  }
  parts.push({name,sha256:sha(raw),bytes:raw.length,nodes:Object.keys(part.tree).length});
}
attach([]);
mkdirSync(output,{recursive:true});
const result = join(resolve(output),'lower'+target+'.json');
writeFileSync(result,JSON.stringify(head)+'\n');
const verifier = fileURLToPath(new URL('./verify.mjs',import.meta.url));
const job = spawnSync(process.execPath,[verifier,resolve(physical),result],{maxBuffer:128*1024*1024});
writeFileSync(join(output,'verifier.stdout'),job.stdout ?? '');
writeFileSync(join(output,'verifier.stderr'),job.stderr ?? '');
if (job.error || job.status!==0) throw Error('independent integer verifier failed: '+String(job.error||job.status));
const verified = JSON.parse(job.stdout);
const minimum = verified.leaves.reduce((v,x) => v===null || BigInt(x.excess)<v? BigInt(x.excess):v,null);
const record = {target,domain:domainId,physical_rows:verified.physical_rows,
  crossing_progressions:verified.crossing_progressions,physical_incidences:verified.incidences,
  nodes:verified.nodes,leaves:verified.leaves.length,least_integer_excess:String(minimum),
  combined_sha256:sha(readFileSync(result)),parts,exit:job.status};
writeFileSync(join(output,'verified.json'),JSON.stringify(record,null,2)+'\n');
console.log(JSON.stringify(record));
