import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {replaySeed} from '../reader.mjs';
import {partition} from './partition.mjs';
import {readAliases} from './aliases.mjs';
import {encodeBlocks} from './encode.mjs';
import {replayBlocks} from './reader.mjs';
import {indexDeclarations,collectSlice,literals,assembleUnits} from './assembly.mjs';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const expected=JSON.parse(read('checked.json')),source=read('../antichain/candidate.lean');
const rows=[];await replaySeed(source,[0,0],{start(i,g,d){rows[i]={g:g.slice(),d};},end(i,e,g,p){Object.assign(rows[i],{e,p});}},true);
const refs=readAliases(source),units=partition(rows,refs,1024),encoded=encodeBlocks(rows,refs,units.units,source);
for(const [key,meta] of Object.entries(expected.binary)){const raw=read(key+'.hex'),generated=Buffer.from(encoded.bytes[key]).toString('hex')+'\n';if(generated!==raw||createHash('sha256').update(raw).digest('hex')!==meta.hex_sha256||encoded.bytes[key].length!==meta.bytes)throw Error('certificate mismatch '+key);}
const actual=replayBlocks(encoded.bytes,1063);for(const [k,v] of Object.entries(expected.physical))if(actual[k]!==v)throw Error('physical mismatch '+k);
const lean=assembleUnits(source,['BlockMemo.lean','BlockData.lean','BlockWorld.lean'].map(read),literals(encoded.bytes,encoded.index,1100),indexDeclarations,collectSlice).source;
if(lean!==read('candidate.lean')||createHash('sha256').update(lean).digest('hex')!==expected.source_sha256)throw Error('registered source mismatch');
console.log(JSON.stringify({sha256:expected.source_sha256,bytes:Buffer.byteLength(lean),actual},null,2));
