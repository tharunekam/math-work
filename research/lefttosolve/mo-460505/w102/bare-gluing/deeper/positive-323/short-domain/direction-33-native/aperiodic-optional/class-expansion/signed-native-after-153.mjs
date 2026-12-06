import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
import {rootedPrior} from './verify-primary-physical-third.mjs';
import {signedNativeCeiling} from './all-marks-signed-projection.mjs';
import {inputs} from '../search-optional.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const digest=b=>createHash('sha256').update(b).digest('hex');

export function refineAfter153(g,k,bank,prior,manifest,global,global55,catalogue,ceiling,decode){
 const j=k===1660?0:1,available=manifest.primary_models[j],allowed=new Set(available.unclassified.map(a=>a[1]));
 if(available.primary!==k||allowed.size!==(j?34:104))throw Error('Wrong root partition');
 const masks=global.signed_domains.map(([support,n,b],i)=>{if(support!==i)throw Error('Support ordering');return decode(b);});
 const native=bank.filter(row=>{const bit=row.id-1;return (masks[row.support][bit>>3]&(1<<(bit&7)))&&(row.support!==19||allowed.has(row.id));});
 const base=Uint8Array.from(prior,(v,i)=>v|global55[i]);
 const result=ceiling(g,catalogue,native,allowed,base);
 for(const row of native)for(const [d,t]of row.cells){const i=g.N*d+t;
  if(result.out[i>>3]>>(i&7)&1)throw Error('A supposedly surviving signed host contradicts the new projection');
 }
 return {bank:native,mask:result.out,result,allowed};
}

export function local153(k,g) {
 const manifest=read('./remaining-after-153.json'),global=read('../../../../template-bank/joint-independent/global-cap/native-36-after-short-256.json'),
 cat=read('../../fixed-host-quotient.json').catalogue,{bank,bits}=rootedPrior(k,g);
 const added=inflateSync(Buffer.from(global.absolute_increment_zlib_base64,'base64'));
 assert.equal(digest(added),global.absolute_increment_sha256);
 const r=refineAfter153(g,k,bank,bits,manifest,global,added,cat,signedNativeCeiling,s=>Buffer.from(s,'base64'));
 const checks=read('./all-marks-after-153.json').models[k===1660?0:1];
 assert.equal(digest(r.mask),checks.sha256);assert.deepEqual(r.result.counts,checks.native_counts);
 assert.equal(r.bank.length,checks.total_native_rows);return r;
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 for(const k of[1660,1664]){const e=inputs(k),g={...e.G,D:e.baseDefects,F:3481},r=local153(k,g);
  console.log(JSON.stringify({primary:k,source_native_rows:r.bank.length,remaining_originals:r.allowed.size,signed_sha256:digest(r.mask)}));}
}
