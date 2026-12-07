import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { checkCandidate as verifyPrior, literalBytes } from '../../../matrix-relabel/root/read-lean.mjs';
import { replayFast } from '../traversal.mjs';
import { rankedCover } from '../wire/ranked-cover.mjs';
import { codeLengths } from '../wire/wire.mjs';
import { makeRankStream } from './pack.mjs';
import { assembleRanked, installRankTables } from './assemble.mjs';
import { verifyRankCandidate } from './read-lean.mjs';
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
const manifest=JSON.parse(read('source.json'));
const samples=calls.map(item=>rankedCover(item,6,3));
const original=read('../../../shared-mask-repair/RootGuided.lean');
if(hash(original)!==manifest.input.sha256)throw Error('Published four-edge input changed');
const kernel=read('../wire/RankedPruning.lean');
if(hash(kernel)!==manifest.kernel_sha256)throw Error('Ranked predicate source changed');
const marker='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem p0';
const conclusion=s=>s.slice(s.indexOf(marker,s.indexOf('namespace W402.BlockNumbers\n')));
for(const choice of manifest.variants){
  const packed=makeRankStream(traces,oldBytes,samples,choice.threshold,codeLengths);
  const result=installRankTables(assembleRanked(original,kernel,packed),packed);
  if(hash(result)!==choice.sha256||Buffer.byteLength(result)!==choice.bytes)throw Error('Reconstruction differs at '+choice.threshold);
  if(conclusion(result)!==conclusion(original)||hash(conclusion(result))!==manifest.coverage_sha256)throw Error('Coverage or target drift');
  if(choice.threshold===0){
    if(result!==read('candidate.lean'))throw Error('Published candidate differs');
    if(/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(result)||Buffer.byteLength(result)>524288)throw Error('Invalid candidate');
    const physical=verifyRankCandidate(result,manifest.physical.tables);
    if(JSON.stringify(physical)!==JSON.stringify(manifest.physical))throw Error('Complete physical replay differs');
    console.log(JSON.stringify(physical));
  }
}
