import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { literals } from '../../../block-certificate/assembly.mjs';
import { checkCandidate as verifyPrior, literalBytes } from '../../../matrix-relabel/root/read-lean.mjs';
import { checkCandidate } from './read-lean.mjs';
import { replayFast } from '../traversal.mjs';
import { selectPrefixes } from '../select.mjs';
import { packGuides, verifyGuideWire, codeLengths } from './wire.mjs';
import { applyGuides, replaceWireTables } from './assemble.mjs';

const read = path => readFileSync(new URL(path,import.meta.url), 'utf8');
const hash = text => createHash('sha256').update(text).digest('hex');
const receipt=JSON.parse(read('source.json'));
const old=read('../../../matrix-relabel/root/candidate.lean');
const meta=JSON.parse(read('../../../matrix-relabel/root/source.json'));
if(hash(old)!==meta.source_sha256)throw Error('Immutable baseline changed');
if(JSON.stringify(verifyPrior(old,meta.decoders))!==JSON.stringify(meta.independent_replay))throw Error('Original certificate');
const oldBytes=literalBytes(old,meta.decoders);
const tagLookup=old.match(/let tag := if index=31[\s\S]*?\(0x([0-9a-f]+) >>>/)[1];
const traces=[],guides=new Map();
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
    const scored=selectPrefixes([ordinary,rows,pivot,first,before,after,visits],4);
    if(scored.saved>0)guides.set(ordinary,scored.mask+1);
  }
});
if(offset!==oldBytes.instructions.length)throw Error('Instruction extent');
const packed=packGuides(traces,oldBytes,guides,codeLengths);
const audited=verifyGuideWire(packed,oldBytes,traces,guides);
if(JSON.stringify(audited)!==JSON.stringify(receipt.wire))throw Error('Binary decoder mismatch');
const helper=read('GuidedPruning.lean').split('namespace W402.EndpointMasks\n\n')[1].split('end W402.EndpointMasks')[0];
const bytes={...oldBytes,instructions:packed.instructions,units:packed.units,tags:packed.tags};
const matrix=replaceWireTables(applyGuides(old,helper,packed),bytes,literals);
if(hash(matrix)!==receipt.matrix_alternative.sha256||JSON.stringify(checkCandidate(matrix,receipt.matrix_alternative.tables))!==JSON.stringify(receipt.matrix_alternative.physical))throw Error('Matrix control');
const conservative=read('../../../complete-closure/candidate.lean');
if(hash(conservative)!==receipt.baseline.sha256)throw Error('Sparse baseline hash');
const baseLengths={...receipt.decoders,instructions:33095,units:6384,tags:44293};
const sparse=literalBytes(conservative,baseLengths);
const bank={...sparse,instructions:packed.instructions,units:packed.units,tags:packed.tags};
const generated=replaceWireTables(applyGuides(conservative,helper,packed),bank,literals);
if(generated!==read('candidate.lean')||hash(generated)!==receipt.source_sha256)throw Error('Regenerated candidate bytes');
const signatureStart = file => {
  const marker='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem p0';
  const i=file.indexOf(marker,file.indexOf('namespace W402.BlockNumbers\n'));
  if(i<0)throw Error('Expected complete 82-part kernel proof');
  return file.slice(i);
};
const conclusion=signatureStart(generated);
if(conclusion!==signatureStart(conservative)||conclusion!==signatureStart(matrix)||hash(conclusion)!==receipt.coverage_and_conclusion_sha256)throw Error('Coverage proof or target declaration changed');
if(Buffer.byteLength(generated,'utf8')!==receipt.bytes||receipt.bytes>524288)throw Error('Canonical source byte limit');
if(/\b(sorry|admit|axiom|native_decide)\b/.test(generated))throw Error('Unexpected proof token');
const replay=checkCandidate(generated,receipt.decoders);
if(JSON.stringify(replay)!==JSON.stringify(receipt.independent_replay))throw Error('Final independent replay');
console.log(JSON.stringify({wire:audited,physical:replay}));
