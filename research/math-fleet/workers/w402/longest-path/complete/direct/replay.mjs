import {readFileSync} from 'node:fs';
import {decompress,compress} from '../codec.mjs';
import {verify} from '../verify.mjs';
import {materialize} from './materialize.mjs';
import {verifyDirect} from './verify.mjs';
const root=new URL('../',import.meta.url);
const original=JSON.parse(readFileSync(new URL('manifest.json',root)));
const signed=JSON.parse(readFileSync(new URL('results.json',import.meta.url)));
for(const entry of original.orders) {
  const n=entry.order, source=Buffer.from(readFileSync(new URL(entry.file,root),'utf8').trim(),'base64');
  const words=decompress(source,entry.bytes),derived=materialize(n,words,verify);
  const result=verifyDirect(n,derived.wire,derived.bank);
  const receipt=signed.orders.find(r=>r.order===n);
  for(const k of Object.keys(result))if(result[k]!==receipt[k])throw Error(n+' receipt '+k);
  if(compress(derived.wire).length!==receipt.wire_lz || compress(derived.bank).length!==receipt.bank_lz)throw Error('codec size');
  console.log(JSON.stringify(result));
}
