import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {buildLeftZDD,unpackZDD,verifyLeftZDD} from './zdd.mjs';

const read=name=>readFileSync(new URL(name,import.meta.url));
const root=resolve(process.argv[2]),source=JSON.parse(readFileSync(root+'/manifest.json')),manifest=JSON.parse(read('manifest.json'));
const sha=b=>createHash('sha256').update(b).digest('hex');
const readSource=i=>{const part=source.chunks[i],raw=readFileSync(root+'/'+part.name);
 assert.equal(raw.length,part.bytes);assert.equal(sha(raw),part.sha256);return raw;};
const blob=Buffer.concat(manifest.parts.map(p=>{const b=read(p.file);assert.equal(b.length,p.bytes);assert.equal(sha(b),p.sha256);return b;}));
assert.equal(manifest.bytes,blob.length);
const layer=i=>{const p=manifest.levels[i],b=blob.subarray(p.offset,p.offset+p.bytes);assert.equal(sha(b),p.sha256);return b;};
const table=unpackZDD(manifest,layer),check=verifyLeftZDD(table,source,readSource);assert.deepEqual(check,manifest.checks);
const rebuilt=buildLeftZDD(source,readSource);assert.equal(rebuilt.root,manifest.root);assert.equal(rebuilt.nodes,manifest.nodes);
for(const l of rebuilt.levels){const raw=[];for(let x of l.pairs){while(x>=128){raw.push(128+x%128);x=Math.floor(x/128);}raw.push(x);}
 assert.deepEqual(Buffer.from(raw),layer(l.bit));}
console.log(JSON.stringify(check));
