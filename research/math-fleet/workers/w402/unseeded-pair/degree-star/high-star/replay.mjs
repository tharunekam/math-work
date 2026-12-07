import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {replaySeed} from './checked-edges.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8'),record=JSON.parse(read('./compacted.json')),source=read('../StarData.lean');
if(createHash('sha256').update(source).digest('hex')!==record.standalone_data_sha256)throw Error('source changed');
const out=await replaySeed(source,[0,0,120,4,4,4,4],{},true);
for(const [key,value] of Object.entries(record.independent))if(out.report[key]!==value)throw Error('replay differs at '+key);
console.log(JSON.stringify(out.report));
