import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {sampleNativeData} from './native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {rebuildScopedNativeTables} from './rebuild-scoped-native-tables.mjs';
import {screenNativeClauses,independentlyCheckNativeMatches,nativeProjectionAfterClauses} from './native-signed-obstruction-bank.mjs';

const here=dirname(fileURLToPath(import.meta.url)),proofs=resolve(here,'../../../nonvector-plane-1/bare-after-39/ambient-mining');
const json=name=>JSON.parse(readFileSync(name,'utf8')),hash=b=>createHash('sha256').update(b).digest('hex');
const c=json(resolve(here,'native-short-equivalences-and-1996.json')).coordinate_catalogue;
const original=json(resolve(here,'native-36-rechecked-through-635483.json')),abs=json(resolve(here,'absolute-signed-635732-with-unary-provenance.json'));
const field=sampleNativeData(c,[]),signed=rebuildScopedNativeTables(field,c,original.signed_domains);
const mask=inflateSync(Buffer.from(abs.bitmask_zlib_base64,'base64'));
if(signed.flat().length!==60185||hash(mask)!==abs.bitmask_sha256)throw Error('Signed native input differs');
const manifest=json(resolve(proofs,'signed-closure-clause-manifest.json')),all=[];
for(const block of manifest.blocks){const p=json(resolve(proofs,block.path));if(p.start!==all.length)throw Error('Nonconsecutive signed clauses');for(const row of p.rows)all.push(row.cells);}
if(all.length!==8453)throw Error('Expected 8453 original clauses');
const forbidden=k=>!!(mask[k>>3]&(1<<(k&7))),result=screenNativeClauses(field,signed,all,forbidden),second=independentlyCheckNativeMatches(field,signed,all,result,forbidden),projected=nativeProjectionAfterClauses(field,signed,result,forbidden,hash);
console.log(JSON.stringify({direct_rejections:result.direct_native_rejections,minus_one:result.newly_unsupported_literals,posting_list_audit:second,projected}));
