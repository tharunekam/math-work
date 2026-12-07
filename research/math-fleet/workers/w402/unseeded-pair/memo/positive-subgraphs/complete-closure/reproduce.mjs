import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {indexDeclarations, collectSlice, assembleUnits} from '../block-certificate/assembly.mjs';
import '../packed-images/reproduce.mjs';

const read = path => fs.readFileSync(new URL(path,import.meta.url),'utf8');
const sha = text => createHash('sha256').update(text).digest('hex');
const expected = JSON.parse(read('./checked.json'));
const original = read('../packed-images/candidate.lean');
if (sha(original) !== expected.base_sha256) throw Error('baseline proof changed');
const numbersStart = original.indexOf('namespace W402.BlockNumbers\n');
const proofStart = original.indexOf('set_option maxRecDepth 100000 in\n',numbersStart);
const numbersEnd = original.indexOf('end W402.BlockNumbers',proofStart)+'end W402.BlockNumbers'.length;
if (!(0 < numbersStart && numbersStart < proofStart && proofStart < numbersEnd)) throw Error('number range');
const data = original.slice(numbersStart,proofStart).trimEnd()+'\n\n';
const proofs = original.slice(proofStart,numbersEnd)+'\n';
if (sha(data+proofs) !== expected.numerical_payload_sha256) throw Error('immutable checked equations');
const blocks = [read('../block-certificate/BlockMemo.lean'),read('../packed-images/BlockData.lean'),read('../packed-images/BlockWorld.lean')];
const identifiers = new Set(blocks.flatMap(block =>
  Array.from(indexDeclarations(block).lex.join('\n').matchAll(/[\p{L}_][\p{L}\p{N}_'!?]*/gu),match => match[0])));
function includeInsertedDependencies(source, roots, index) {
  return collectSlice(source,[...new Set([...roots,...identifiers])],index);
}
const result = assembleUnits(read('../antichain/candidate.lean'),blocks,{data,proofs},indexDeclarations,includeInsertedDependencies).source;
const originalOriented = read('../../interchange/OrientedCopy.lean');
function objectId(s) {
  const b=Buffer.from(s,'utf8');
  return createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
}
if (objectId(originalOriented)!==expected.oriented_copy_blob) throw Error('immutable oriented embeddings');
const indexed = text => {
  const indexed = indexDeclarations(text);
  return new Map(indexed.blocks.map(b=>[b.full,indexed.lines.slice(b.start,b.end).join('\n').trim()]));
};
const before=indexed(original),after=indexed(result),oriented=indexed(originalOriented);
const added=[...after.keys()].filter(name=>!before.has(name));
if (before.size !== expected.prior_declarations || after.size !== expected.complete_declarations ||
    JSON.stringify(added)!==JSON.stringify(expected.added_original_declarations)) throw Error('declaration inventory');
for (const [name,body] of before) if (after.get(name)!==body) throw Error('changed proof '+name);
for (const name of added) if (oriented.get(name)!==after.get(name)) throw Error('changed source of '+name);
if (result!==read('./candidate.lean') || Buffer.byteLength(result)!==expected.bytes ||
    sha(result)!==expected.source_sha256) throw Error('registered single file differs');
console.log(JSON.stringify({bytes:expected.bytes,sha256:expected.source_sha256,added,
  unchanged:before.size,total:after.size,ground_payload:sha(data+proofs)}));
