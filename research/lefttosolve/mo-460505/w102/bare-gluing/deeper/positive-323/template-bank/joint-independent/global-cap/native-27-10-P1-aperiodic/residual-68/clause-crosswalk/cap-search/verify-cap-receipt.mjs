import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {dirname, resolve, isAbsolute} from 'node:path';
import {fileURLToPath} from 'node:url';
import {sampleNativeData} from '../../../../native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {rebuildScopedNativeTables} from '../../../../rebuild-scoped-native-tables.mjs';
import {verifyShapeArc} from './replay-native-shape-arc.mjs';

const here=dirname(fileURLToPath(import.meta.url));
const base=resolve(here,'../../../..');
const read=path=>JSON.parse(readFileSync(path,'utf8'));
const hash=data=>createHash('sha256').update(data).digest('hex');
const catalogue=read(resolve(base,'native-short-equivalences-and-1996.json')).coordinate_catalogue;
const prior=read(resolve(base,'native-36-rechecked-through-635483.json'));
const eq=[[38,85],[119,1310],[314,1260],[423,460],[870,884],[901,1367]];
const names=process.argv.slice(2);
if (!names.length) throw Error('Supply one or more immutable shape-arc/<ID>-<wave>.json receipts.');
for (const filename of names) {
 const input=read(isAbsolute(filename) ? filename : resolve(here,filename));
 const conditional=input.condition, id=conditional?.[1]?.[1];
 if(JSON.stringify(conditional)!==JSON.stringify([[27,10],[19,id]]))throw Error('Unexpected condition');
 const field=sampleNativeData(catalogue,conditional);
 const unpack=key=>{const raw=inflateSync(Buffer.from(input[key+'_zlib_base64'],'base64'));if (hash(raw)!==input[key+'_sha256']) throw Error('Digest mismatch on '+key);return JSON.parse(raw);};
 const signedIDs=unpack('conditional_input_rows'),groups=unpack('geometry_groups'),tree=unpack('tree');
 const masks=prior.signed_domains.map(([support,n,old])=>{const bytes=Buffer.from(old,'base64'),out=Buffer.alloc(bytes.length);for(const id of signedIDs[support]){
   if(!(bytes[(id-1)>>3]&(1<<((id-1)&7))))throw Error('Unregistered signed-model ID');
   out[(id-1)>>3]|=1<<((id-1)&7);
 }return [support,signedIDs[support].length,out.toString('base64')];});
 const rows=rebuildScopedNativeTables(field,catalogue,masks);
 const restricted=new Uint8Array(2187);for(const d of input.induced_nonshort)restricted[d]=1;
 const result=verifyShapeArc(field,rows,restricted,eq,tree,groups);
 if(input.exhausted!==result.exhausted)throw Error('Certificate and computed exhaustion differ');
 console.log(JSON.stringify({specimen:323,condition:conditional,tree_sha256:input.tree_sha256,...result}));
}
