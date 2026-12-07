import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { checkCandidate as verifyPrior, literalBytes } from '../../../matrix-relabel/root/read-lean.mjs';
import { replayFast } from '../traversal.mjs';
import { rankedCover, bench } from './ranked-cover.mjs';
import { codeLengths } from './wire.mjs';
const read=path=>readFileSync(new URL(path,import.meta.url),'utf8');
const hash=s=>createHash('sha256').update(s).digest('hex');
const old=read('../../../matrix-relabel/root/candidate.lean');
const meta=JSON.parse(read('../../../matrix-relabel/root/source.json'));
if(hash(old)!==meta.source_sha256)throw Error('Immutable baseline changed');
if(JSON.stringify(verifyPrior(old,meta.decoders))!==JSON.stringify(meta.independent_replay))throw Error('Original certificate');
const oldBytes=literalBytes(old,meta.decoders);
const tagLookup=old.match(/let tag := if index=31[\s\S]*?\(0x([0-9a-f]+) >>>/)[1];
const traces=[], calls=[];
let ordinary=-1,offset=0;
replayFast(oldBytes,1063,{tagLookup},{
  embedding(){}, // verifyPrior checked these same graph embeddings above.
  instruction(i,tag,escape){
    if(i!==traces.length)throw Error('Observation order');
    const expand=![22,23,24,25].includes(tag);
    if(expand)ordinary++;
    traces.push([tag,Number(escape),offset,expand?ordinary:-1]);
    if(escape)offset++;
    const count=tag===23?1:(tag===24||tag===25?2:0);
    for(let n=0;n<count;n++) {
      while(offset<oldBytes.instructions.length && oldBytes.instructions[offset++]>=128)continue;
    }
  },
  geometry(rows,pivot,first,before,after,visits){
    if(first!==null)return;
    calls.push([ordinary,rows,pivot,before,after,visits]);
  }
});
if(offset!==oldBytes.instructions.length)throw Error('Instruction extent');
const reports=[];
for(const depth of [6,8,10,12]){
  const rows=calls.map(x=>rankedCover(x,depth,3));
  reports.push({depth,variants:[0,35,65,100,140].map(threshold=>({threshold,...bench(rows,traces,codeLengths,threshold)}))});
}
const expected=JSON.parse(read('source.json')).ranked_prefix_alternative.screened_statistics;
if(JSON.stringify(reports)!==JSON.stringify(expected))throw Error('Ranked geometry replay differs');
console.log(JSON.stringify(reports));
