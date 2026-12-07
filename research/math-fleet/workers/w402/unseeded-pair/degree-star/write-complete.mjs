import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {compose} from './compose-complete.mjs';
const read=p=>readFileSync(new URL(p,import.meta.url),'utf8');
if(process.argv.length!==3)throw Error('Pass the destination for the assembled research theorem');
const source=compose(read('../memo/positive-subgraphs/antichain/candidate.lean'),read('./SubcubicResearch.lean'),['../../seeded-d4/forbidden/CloseWhen.lean','./StarPlacement.lean','./HighStarPhysical.lean','./StarData.lean','./StarGround.lean','./DegreeCases.lean'].map(read),read('./RegisteredConclusion.lean.in'));
const record=JSON.parse(read('./full-size.json'));if(Buffer.byteLength(source)!==record.utf8_bytes||createHash('sha256').update(source).digest('hex')!==record.source_sha256)throw Error('full source identity mismatch');
writeFileSync(process.argv[2],source);
