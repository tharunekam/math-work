import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {unpackWire} from '../../longest-path/complete/direct/packed/wire.mjs';
import {expandBank} from '../../longest-path/complete/direct/packed/permutations.mjs';
import {cascade} from './domains.mjs';
import {inspectForest} from './forest.mjs';

const here = import.meta.url;
const read = path => readFileSync(new URL(path,here),'utf8');
const digest = text => createHash('sha256').update(text).digest('hex');
const direct = read('../../longest-path/complete/direct/verify.mjs');
if (digest(direct) !== '8d04bee87614daa16d46d154e3fbcb85192640904bcac243ff487c0dcd4511b0') throw Error('reference interpreter changed');
// The additional callback sees only the preorder interval already closed by
// the immutable interpreter. Every original input check still runs.
const seal = 'function seal() {active.delete(id);closed[id]={g,marks};}';
if (direct.split(seal).length!==2) throw Error('expected one original seal');
const measured = direct.replace(seal,
  'function seal() {active.delete(id);closed[id]={g,marks};observer.closed?.(id,next);}');
const {verifyDirect} = await import('data:text/javascript;base64,'+Buffer.from(measured).toString('base64'));
const expected = JSON.parse(read('./results.json'));
const reasons = new Map(Object.entries(expected.reason_ids).map(([id,why])=>[why,Number(id)]));
for (const reference of expected.orders) {
  const key = String(reference.order).padStart(2,'0');
  const data = JSON.parse(read('../../longest-path/complete/direct/packed/order'+key+'.json'));
  const wire = unpackWire(Buffer.from(data.wire,'base64'));
  const bank = expandBank(reference.order,Buffer.from(data.bank,'base64'));
  const result = inspectForest(reference.order,wire,bank,verifyDirect,(order,rows,marks,paths)=>{
    const verdict = cascade(order,rows,marks,paths);
    if (!verdict.closed) return 0;
    const id = reasons.get(verdict.why);
    if (!id) throw Error('unregistered conclusion: '+verdict.why);
    return id;
  });
  const cutList = JSON.stringify(result.cuts)+'\n';
  if (cutList !== read('./cuts/order'+key+'.json')) throw Error('cut mismatch at order '+key);
  if (digest(cutList) !== reference.cut_list_sha256) throw Error('list digest mismatch');
  for (const field of ['order','original','closed','retained','dag']) {
    if (result[field]!==reference[field]) throw Error('mismatch at '+key+' field '+field);
  }
  console.log(key,result.original,result.closed,result.retained,result.cuts.length);
}
