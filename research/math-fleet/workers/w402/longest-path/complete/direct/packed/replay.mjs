import {readFileSync} from 'node:fs';
import {unpackWire,packWire} from './wire.mjs';
import {expandBank,compactBank} from './permutations.mjs';
import {verifyDirect} from '../verify.mjs';
const meta=JSON.parse(readFileSync(new URL('./manifest.json',import.meta.url)));
for(const r of meta.orders) {
  const tag=String(r.order).padStart(2,'0');
  const input=JSON.parse(readFileSync(new URL('./order'+tag+'.json',import.meta.url)));
  const wire=Buffer.from(input.wire,'base64'),bank=Buffer.from(input.bank,'base64');
  if(input.order!==r.order || wire.length!==r.wire_bytes || bank.length!==r.bank_bytes)throw Error('archive size');
  const raw=unpackWire(wire),table=expandBank(r.order,bank);
  if(!Buffer.from(packWire(raw)).equals(wire) || !Buffer.from(compactBank(r.order,table)).equals(bank))throw Error('codec roundtrip');
  const proof=verifyDirect(r.order,raw,table);
  for(const f of ['nodes','embeddings','paths','cycle_queries'])if(proof[f]!==r[f])throw Error('graph proof '+f);
  console.log(JSON.stringify(proof));
}
