import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {resolve} from 'node:path';
function repairSegment(s){const from='  rw [Program.visit, instruction, done]\n  change some (p.seal position board result) = some result',to='  rw [Program.visit, instruction]\n  change Option.map (p.seal position board)\n    (forest (p.visit fuel) children ⟨position+1, after, .empty⟩) = some result\n  rw [done]\n  change some (p.seal position board result) = some result';if(s.split(from).length!==2)throw Error('Expected one original segmented forest proof');return s.replace(from,to);}
const read=path=>readFileSync(path,'utf8');
const full=JSON.parse(read(new URL('./source.json',import.meta.url)));
const prior=read(resolve(process.argv[2],full.original_source));
const expected=read(new URL('./LayerLeaf.lean',import.meta.url));
const hash=s=>createHash('sha256').update(s).digest('hex');
if(hash(prior)!==full.original_sha256||repairSegment(prior)!==expected||hash(expected)!==full.sha256||Buffer.byteLength(expected)!==full.bytes)throw Error('Layer segment reconstruction changed');
console.log(JSON.stringify({bytes:full.bytes,sha256:full.sha256,registered:full.registered_path}));
