import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {allTemplateTables} from '../../../nonvector-plane-1/native-pair-census/pencil-41/verify-through-vector-spaces.mjs';
import {geometry} from './two-native-waves.mjs';
import {verifyNativeGrades,verifyTwoHostPencil} from './verify-row.mjs';
const [data,geometryPath,physicalPath,certificate]=process.argv.slice(2);
if(!certificate)throw Error('Usage: node verify-primary-native-census.mjs SHORT_DOMAIN GEOMETRY45 PRIMARY_FIXED_FLAGS CERTIFICATE');
const json=p=>JSON.parse(readFileSync(p)),sha=b=>createHash('sha256').update(b).digest('hex'),binary=s=>inflateSync(Buffer.from(s,'base64'));
const cert=json(certificate),k=cert.primary_template,f=cert.family,home=dirname(fileURLToPath(import.meta.url));
const raw=readFileSync(geometryPath),flags=readFileSync(physicalPath);
if(sha(raw)!=='027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323')throw Error('coordinate source');
const fixed=json(join(home,'primary-45-fixed-points.json')).models[k].at(-1);
if(sha(flags)!==fixed.physical||sha(flags)!==cert.physical_sha256)throw Error('physical primary fixed point');
const g=geometry(raw),native=g.D,first=json(join(data,'vector-1297-rare-models.json')).find(q=>q.template===k&&q.t===1834).table;
if(native[f.axis]!==f.total||f.total===0)throw Error('given mandatory native line');
const old=json(join(data,'signed1834-'+k+'-full-45-mask.json')),horn=json(join(data,'signed1834-saturated-affine-horn.json')).models.find(q=>q.template===k).mask;
const negativeMask=binary(old.bitmask_zlib_base64),increment=binary(horn.z);
if(sha(negativeMask)!==old.bitmask_sha256||sha(increment)!==horn.sha)throw Error('old signed mask');
for(let i=0;i<negativeMask.length;i++)negativeMask[i]|=increment[i];
const templateBank=process.env.W102_CANONICAL_TEMPLATE_BANK?readFileSync(process.env.W102_CANONICAL_TEMPLATE_BANK):Uint8Array.from(allTemplateTables().balanced.flat());
if(sha(templateBank)!=='e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4')throw Error('signed table order');
const outcome=verifyNativeGrades({...g,baseSigned:native,first,second:first,flags,negativeMask,templateBank,additional:[],axis:f.axis,total:f.total,proof:f.proof});
if(JSON.stringify(outcome)!==JSON.stringify(f.literal))throw Error('partition counts');
const signatures=r=>r.map(h=>JSON.stringify(h.cells)).sort();
if(JSON.stringify(signatures(f.proof.good))!==JSON.stringify(signatures(f.cases)))throw Error('omitted local table');
let joins=0,open=0;
for(const h of f.cases){
 if(!h.witness){if(h.joins!==0)throw Error('invalid open row');open++;continue;}
 if(h.witness.reason!=='capacity')throw Error('unsupported rejection');
 const n=verifyTwoHostPencil({...g,native,flags,primary:first,secondary:first,additionalHosts:[h.cells],extra:[[1322,0],[271,850],[1121,850],[1308,850]],witness:h.witness});
 if(n!==h.joins)throw Error('different physical proof length');
 joins+=n;
}
console.log(JSON.stringify({primary:k,axis:f.axis,total:f.total,finite:outcome.tested,individually_admitted:f.cases.length,physical_capacity_eliminations:f.cases.length-open,remaining:open,joins}));
