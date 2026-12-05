import fs from 'node:fs';
import assert from 'node:assert/strict';
const cert=JSON.parse(fs.readFileSync(new URL('certificates.json',import.meta.url),'utf8'))[Number(process.argv[2])];
const key=r=>r.slice().sort((a,b)=>a-b).join(',');
const input=fs.readFileSync(process.argv[3],'utf8').trim().split(/\n/).map(s=>s.trim().split(/\s+/).map(Number));
const lines=new Set(input.map(key));
const known=new Set(cert.seed);assert.equal(known.size,3);
for(const [a,b,c] of cert.steps){assert(a!==b&&known.has(a)&&known.has(b));assert(!known.has(c));assert(lines.has(key([a,b,c])));known.add(c);}
assert.equal(known.size,14);assert.deepEqual([...known],cert.points);
console.log(cert.packet,'seed',cert.seed,'forces',known.size,'points');
