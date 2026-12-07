import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
import { createHash } from 'node:crypto';
import { classify } from './complete.mjs';
import { verify } from './verify.mjs';
import { decompress } from './codec.mjs';
const dir=dirname(fileURLToPath(import.meta.url));
const manifest=JSON.parse(readFileSync(join(dir,'manifest.json'),'utf8'));
for(const row of manifest.orders) {
  const packed=Buffer.from(readFileSync(join(dir,row.file),'utf8').trim(),'base64');
  const plain=decompress(packed,row.bytes);
  if(packed.length!==row.packed_bytes)throw Error('compressed size');
  const hash=createHash('sha256').update(plain).digest('hex');
  if(hash!==row.sha256)throw Error('decompressed wire identity');
  if(process.argv.includes('--regenerate')) {
    const proposal=classify(row.order,{trace:true,audit:'sample'});
    if(!proposal.complete || !Buffer.from(plain).equals(Buffer.from(proposal.trace)))throw Error('search reproduction');
  }
  const got=verify(row.order,plain);
  for(const key of Object.keys(got))if(got[key]!==row[key])throw Error(row.order+' checksum '+key);
  console.log(JSON.stringify({...got,sha256:hash}));
}
