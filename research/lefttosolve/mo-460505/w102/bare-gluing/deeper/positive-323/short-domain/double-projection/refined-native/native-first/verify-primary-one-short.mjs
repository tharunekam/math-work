import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {projectInitialTables} from './verify-initial-signed.mjs';

const directory=process.argv[2];
if(!directory) throw Error('Usage: node verify-primary-one-short.mjs RECONSTRUCTED_BARE_INPUTS');
const hash=x=>createHash('sha256').update(x).digest('hex');
const labels=readFileSync(join(directory,'labels.bin'));
const signs=readFileSync(join(directory,'flags.bin'));
if(hash(labels)!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981' ||
   hash(signs)!=='02a140bb3bed664947680fb5cdf201cfe847406cb47db7574140de55e5dbeede') throw Error('unknown bare physical input');
const N=2187;
const status=x=>signs[labels.readUInt32LE(4*(120*N+x))];
if(status(265)!==1||status(747)!==1||status(1970)!==2) throw Error('incorrect fragment-120 flags');
function add(a,b) {let x=0;for(let p=1;p<2187;p*=3)x+=p*((Math.floor(a/p)%3+Math.floor(b/p)%3)%3);return x;}
const d=add(265,add(747,747));
if(Math.min(d,add(d,d))!==1223 || add(265,add(747,1970))!==0) throw Error('wrong original-coordinate triple');
const base=new URL('../../../',import.meta.url);
const input=JSON.parse(readFileSync(new URL('direct-census.json',base))).sample_record;
const onlyOne=new Uint8Array(Math.ceil(N*N/8)),i=N*1223;
onlyOne[i>>3]=1<<(i&7);
const projection=projectInitialTables(input,onlyOne);
if(projection.eliminated_by_prior_signed_cells.some(r=>r.forbidden[0]!==1223||r.forbidden[1]!==0)) throw Error('unexpected excluded table');
const expect=JSON.parse(readFileSync(new URL('vector-1297-rare-models.json',base))).filter(r=>r.t===1834);
const key=r=>JSON.stringify(r.map(c=>c.slice()).sort((a,b)=>a[0]-b[0]));
if(JSON.stringify(projection.remaining.map(key).sort())!==JSON.stringify(expect.map(r=>key(r.table)).sort())) throw Error('different primary tables');
console.log(JSON.stringify({signed_hypothesis:[1297,1834],all_ambient_spaces:121,all_marked_local_tables:108,
                           original_supported_spaces:1,compatible_original_signed_tables:6,interior:[[120,265],[120,747]],
                           exterior:[120,1970],forbidden:[1223,0],remaining_primary_templates:expect.map(r=>r.template).sort((a,b)=>a-b)}));
