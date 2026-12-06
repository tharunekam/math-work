import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {physicalSignedCase} from './verify-physical-delta.mjs';
import {fixedNativeInputs,survivingMandatoryDomain} from './verify-next-domain.mjs';
import {directPhysical,auditDirect,localLineFlags} from './verify-local-fourth.mjs';
import {inputs} from '../search-optional.mjs';
import {filterNativeUniverse} from '../../filter-all-original-supports.mjs';
import {testTwoHosts} from '../../../double-projection/refined-native/find-mandatory-pencils.mjs';
import {verifyTwoHostPencil} from '../../../double-projection/refined-native/verify-row.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');

export function advanceHost(g, state, row, bank, checks) {
  const {flags, prior, hosts} = state;
  const {direct, audit, local, gather, filter, capacity, verifyCapacity, digest} = checks;
  const nextHosts = [...hosts, row.cells];
  const certificate = direct(g, flags, nextHosts);
  const receipt = {
    support: row.support, id: row.id, cells: row.cells,
    input_flags: digest(flags), input_negative: digest(prior)
  };
  if (certificate.status === 'excluded') {
    receipt.status = 'excluded_by_join';
    receipt.individually_checked_joins = audit(g, flags, nextHosts, certificate);
    receipt.contradiction = certificate;
    return {receipt};
  }
  const propagated = local(g, flags, nextHosts, certificate.strengthened);
  const result = gather(g, nextHosts, propagated.flags, prior, bank, filter, capacity, verifyCapacity);
  receipt.geometry = {
    inside_added: certificate.additional, outside_added: propagated.added,
    edges: propagated.edges, unions: propagated.merges,
    output_flags: digest(propagated.flags), output_negative: digest(result.negative)
  };
  receipt.next = result.receipt;
  receipt.status = result.receipt.retained.length ? 'bounded' : 'excluded_by_mandatory_domain';
  return {receipt, state: {flags: propagated.flags, prior: result.negative, hosts: nextHosts}};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const relative = process.argv[2];
  if (!relative) throw Error('Usage: node verify-conditional-descendant.mjs PATH_RELATIVE_TO_THIS_MODULE');
  const record = read(relative);
  assert.deepEqual(record.assumptions, {specimen:323, signed:[1297,33], primary:1664, secondary:19});
  const E = inputs(1664), g = {...E.G, F:3481, D:E.baseDefects};
  const root = read('../../primary-1664-native-35.json').cases[19];
  const {bank,prior} = fixedNativeInputs(1664);
  const checks = {direct:directPhysical,audit:auditDirect,local:localLineFlags,gather:survivingMandatoryDomain,
    filter:filterNativeUniverse,capacity:testTwoHosts,verifyCapacity:verifyTwoHostPencil,digest:hash};
  let state = {flags:physicalSignedCase(1664,19), prior, hosts:[E.primary,root.cells]};
  const eligible = read('./fixed-binary-1664/capacity-019-all56.json').retained;
  assert.equal(record.path[0][0],0);
  assert.ok(eligible.includes(record.path[0][1]));
  for (let i=0; i<record.path.length; i++) {
    const [s,id] = record.path[i], row = bank.find(r=>r.support===s && r.id===id);
    assert.ok(row);
    const next = advanceHost(g,state,row,bank,checks);
    if (i+1 === record.path.length) {
      assert.deepEqual(next.receipt,record.last);
    } else {
      assert.ok(next.state && next.receipt.status==='bounded');
      const [ns,ni]=record.path[i+1];
      assert.equal(ns,next.receipt.next.mandatory_support);
      assert.ok(next.receipt.next.retained.includes(ni));
      state=next.state;
    }
  }
  console.log(JSON.stringify({path:record.path,status:record.last.status,
    next_support:record.last.next?.mandatory_support,remaining:record.last.next?.retained}));
}
