import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
import {replayLiftWithBinaryPairs} from './replay-sidon-lifts-with-bare-joins.mjs';
import {internalSidonLifts} from './test-internal-sidon-lifts.mjs';
const [graphsPath,framesPath,archivePath]=process.argv.slice(2);
if(!archivePath)throw Error('Expected CATALOGUE FRAMES ARCHIVE');
const read=p=>JSON.parse(readFileSync(p)),f=read(framesPath),graphs=read(graphsPath),archive=read(archivePath),e=literalSpecimen323(),expected=Buffer.from(archive.case_bytes_base64,'base64');
if(createHash('sha256').update(expected).digest('hex')!==archive.case_sha256||expected.length!==archive.case_count)throw Error('Invalid case-byte archive');
let pos=0,count=0;
for(const b of archive.source_blocks){
 const record=archive.kind==='transverse'?replayLiftWithBinaryPairs(e.A,graphs,e.orig,b.start,b.stop):internalSidonLifts(e.A,graphs,f,e.orig,b.h);
 const codes=record.encoded||record.codes,remaining=record.unresolved||record.remaining;
 if(codes.length!==b.n||remaining.length!==b.unresolved)throw Error('Block identity mismatch');
 for(const value of codes){if(expected[pos++]!==(value&255))throw Error('Case mismatch at '+(pos-1));}
 count+=remaining.length;
}
if(pos!==expected.length)throw Error('Unconsumed case bytes');
console.log(JSON.stringify({power:archive.graph_power,kind:archive.kind,cases:pos,pending_before_final_binary_proof:count,sha256:archive.case_sha256}));
