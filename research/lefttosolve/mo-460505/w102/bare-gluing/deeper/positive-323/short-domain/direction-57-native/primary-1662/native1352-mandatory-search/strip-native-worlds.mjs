import {readFileSync,writeFileSync,existsSync} from 'node:fs';
import {inflateSync,gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {stripOriginalMarkedProofs} from './strip-original-marked-proofs.mjs';
const [repo,inputDir,outfile,...ids]=process.argv.slice(2);
if(!outfile||!ids.length)throw Error('usage: node strip-native-worlds.mjs REPO PACKED_DIRECTORY OUTPUT WORLD_ID...');
const base=join(repo,'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323'),json=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex');
const flags=new Uint8Array(7612947);
for(const i of [0,1150,2300,3450]){
  const j=json(join(base,'short-domain','bare-physical-flags-'+i+'.json')),b=inflateSync(Buffer.from(j.flags_zlib_base64,'base64'));
  if(sha(b)!==j.sha256)throw Error('source physical shard hash');flags.set(b,2187*i);
}
const overlay=json(join(base,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
for(const k of overlay.new_exterior_indices){if(flags[k]===1)throw Error('inconsistent exterior');flags[k]=2;}
if(sha(flags)!==overlay.physical_sha256)throw Error('full physical ledger');
const original=json(join(base,'short-domain/direction-33-native/fixed-host-quotient.json')).catalogue;
const prior=json(join(base,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-665319.json'));
const absolute=inflateSync(Buffer.from(prior.bitmask_zlib_base64,'base64'));if(sha(absolute)!==prior.bitmask_sha256)throw Error('full absolute signs');
const packets=[],cuts=[];
for(const arg of ids){
  const id=Number(arg);if(!Number.isInteger(id))throw Error('original world must be numeric');
  const name=join(inputDir,'world-'+id+'.json.gz'),b=readFileSync(name),j=JSON.parse(gunzipSync(b));
  const check=json(join(inputDir,'world-'+id+'.verified.json'));
  if(j.original!==id||!j.complete||check.open!==0||sha(b)!==check.gzip_sha256||sha(gunzipSync(b))!==check.raw_sha256)throw Error('unverified native-world input');
  for(const node of j.nodes)packets.push({required:[id,node.prefix,node.mark],rows:node.physical});
  cuts.push([id,check.raw_sha256,check.nodes,check.signed]);
}
const result=stripOriginalMarkedProofs({flags,absolute,original,packets});result.worlds=cuts;result.unconditional_physical_sha256=overlay.physical_sha256;result.unconditional_signed_mask_sha256=prior.bitmask_sha256;
writeFileSync(outfile,JSON.stringify(result)+'\n');
const arities={};for(const v of result.proofs)arities[v.signed.length]=(arities[v.signed.length]||0)+1;
console.log(JSON.stringify({worlds:cuts.length,candidates:result.candidates,successful:result.successful_traces,distinct:result.distinct,kept:result.proofs.length,arities,unary:result.proofs.filter(q=>q.signed.length===1).map(v=>v.signed[0])}));
