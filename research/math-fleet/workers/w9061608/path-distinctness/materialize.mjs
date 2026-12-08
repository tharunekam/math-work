import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const [destination]=process.argv.slice(2);
if(!destination)throw Error('usage: node materialize.mjs OUTPUT_LEAN');
const here=dirname(fileURLToPath(import.meta.url));
const digest=source=>createHash('sha256').update(source).digest('hex');
let source=readFileSync(join(here,'../guarded-endpoints/Candidate.lean'),'utf8');
if(digest(source)!=='3fb9af205251996c18ef3dfa3a483ab117b36463cc12f5d57495a54412c50481')throw Error('unexpected graph input');
for(const [before,after] of JSON.parse(readFileSync(join(here,'edits.json')))){
  if(source.split(before).length!==2)throw Error('source change is not unique');
  source=source.replace(before,after);
}
if(digest(source)!=='b3e9a72e12014d2ee2580897ad1daa4bef46715495d226df3f01365116846a29'||Buffer.byteLength(source)!==524024)throw Error('unexpected graph proof');
writeFileSync(destination,source);
