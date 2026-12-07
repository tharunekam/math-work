import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {partition} from './partition.mjs';
import {assemble} from './assemble.mjs';
import {auditProfiles} from './audit.mjs';
import {decodeParity} from '../../native/compact23-packed/parity/decode.mjs';
import {replayMatchings} from '../../native/compact23-packed/parity/replay-matchings.mjs';
import {verifyPacked} from '../../native/compact23-packed/affine/verify.mjs';
const read=n=>readFileSync(new URL(n,import.meta.url),'utf8'),sha=s=>createHash('sha256').update(s).digest('hex');
const man=JSON.parse(read('manifest.json')),dir='../../native/compact23-packed/';
const p=JSON.parse(read(dir+'parity/manifest.json')),a=JSON.parse(read(dir+'affine/manifest.json'));
const payload={data:read(dir+'parity/matching-data.txt').trimEnd(),bits:p.matching_bits,families:p.families};
assert.equal(sha(payload.data),p.matching_stream_sha256);
const records=read(dir+'affine/rows.tsv').trimEnd().split('\n').map(line=>{const [w,n,s]=line.split('\t');return [Number(w),Number(n),s];});
const words=records.map(r=>r[0]);assert.equal(sha(JSON.stringify(words)),p.sorted_boards_sha256);
const verified=verifyPacked({tables:JSON.parse(read(dir+'affine/codebook.json')),encoded:records},a.capacities,words);
assert.deepEqual(verified,a.exact_replay);
const decoded=decodeParity(payload),groups=partition(payload);
const physical=auditProfiles(groups,decoded),left=replayMatchings(decoded,true);
assert.deepEqual(left.reports,p.matching_replay);assert.deepEqual(left.all,words);
const aux=Object.fromEntries(['shelf','packed','finish','registered'].map(n=>[n,read(n+'.lean.inc')]));
const source=assemble(read(dir+'bound/PortableContinuations.lean'),read('../proofs/'+man.prior_file),
  read(dir+'parity/EvenFourteen.lean'),groups,words,aux);
assert.equal(source,read(man.file));
assert.equal(sha(source),man.sha256);
assert(Buffer.byteLength(source)===man.bytes&&man.bytes<512*1024);
console.log(JSON.stringify({sha256:sha(source),bytes:man.bytes,physical,
  matching_traversal_nodes:left.reports.reduce((n,r)=>n+r.nodes,0),words:words.length,
  affine_windows:verified.windows,positive_splits:verified.splits,terminal_bounds:verified.leaves,
  strict_minimum_margin:verified.strict_minimum_margin}));
