import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {nearCover} from './near-tree.mjs';
import {encodeHigh,verifyNear} from './near-codec.mjs';
const {decodeFootprint}=await import(pathToFileURL(process.argv[2]).href);
const positive=decodeFootprint(Buffer.from(readFileSync(process.argv[3],'utf8').trim(),'base64')).yes;
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
const hash=b=>createHash('sha256').update(b).digest('hex');
for(const g of JSON.parse(read('manifest.json')).goals){
 const raw=Buffer.from(read('../cores-'+g.need+'.b64'),'base64'),chosen=positive.filter(([m])=>m.toString(2).replaceAll('0','').length<=g.near).map(([mask])=>({mask}));
 assert.equal(chosen.length,g.footprints);
 for(let i=0;i<raw.length;){const mask=raw.readUIntLE(i,3);chosen.push({mask});i+=3;for(let x=mask;x;x&=x-1)i+=3;}
 assert.equal(chosen.length,g.footprints+g.obstruction_cores);
 const built=nearCover(chosen,g.near-1),body=Buffer.concat(g.pages.map(p=>{const b=Buffer.from(read(p.file),'base64');assert.equal(b.length,p.bytes);assert.equal(hash(b),p.sha256);return b;}));
 assert.equal(hash(body),g.sha256);assert.deepEqual(Buffer.from(encodeHigh(built.tree)),body);
 const receipt=verifyNear(body,built.edges,g.near-1);for(const [key,v] of Object.entries(receipt))assert.equal(g[key],v);
 console.log(JSON.stringify({near:g.near,...receipt}));}
