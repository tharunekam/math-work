import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {prepareAugmented} from './augmented-intersections/verify-augmented-leaves.mjs';
import {filterNativeUniverse} from './filter-all-original-supports.mjs';
import {rebuildNativeRows} from '../../template-bank/joint-independent/global-cap/native-quotient-enumeration.mjs';

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const k=Number(process.argv[2]);if(![1660,1664].includes(k))throw Error('Usage: node verify-conditional-native-domains.mjs 1660|1664');
const E=prepareAugmented(k),sha=a=>createHash('sha256').update(a).digest('hex');
const expect=read('./conditional-all-36-native-domains.json').models.find(m=>m.primary===k);
const q=read('./mandatory-35-signed-projection.json'),allowed=new Set(q.models.find(x=>x.primary===k).possible_marked_orbits.map(([d,t])=>2187*d+t));
const previous=read('../../global-vector-hosts/absolute-signed-635426.json');
const mask=inflateSync(Buffer.from(previous.bitmask_zlib_base64,'base64'));
for(const d of [148,1266,1297]){const i=2187*d+1834;mask[i>>3]|=1<<(i&7);}
if(sha(mask)!=='370956d79fcb8c30f7c86964c9bd7480db8d1466f1de5eea9223f119a24f04ea')throw Error('absolute signed comparison');
for(let i=0;i<mask.length;i++)mask[i]|=E.physicalNegative[i];
const {N,add,sub,rep}=E.G;
for(let d=1;d<N;d++)if(rep[d]===d)for(let t=1;t<N;t++){const h=rep[t];if(h===d)continue;const a=rep[add(d,t)],b=rep[sub(d,t)];if(d!==Math.min(d,a,b)||![d,h,a,b].some(x=>q.projective_nonshort_native_axes.includes(x))||allowed.has(N*d+t))continue;for(const x of [d,a,b]){const j=N*x+t;mask[j>>3]|=1<<(j&7);}}
if(sha(mask)!==expect.raw_premise_digest)throw Error('per-primary native signed input');
const folder='../../template-bank/joint-independent/global-cap/';
const old=read(folder+'native-36-original-survivor-bitmaps.json').supports,absoluteRows=read(folder+'native-36-rechecked-through-635429.json').signed_domains;
const catalogue=read('./fixed-host-quotient.json').catalogue,nativeRows=[];
rebuildNativeRows(catalogue,old.map((p,i)=>({...p,survivor_bitmap:absoluteRows[i][2]})),Array.from({length:36},()=>new Set()),row=>nativeRows.push(row));
if(nativeRows.length!==60185)throw Error('wrong original signed native domains');
const result=filterNativeUniverse({...E.G,F:3481},{flags:E.bare,mask,first:E.primary,nativeRows});
const canonical=cs=>JSON.stringify(cs.slice().sort((a,b)=>a[0]-b[0]));
const fixed=new Set(E.cases.filter(row=>row.outcome==='retained').map(row=>canonical(row.cells)));
const counts=[],domains=result.buckets.map((rows,i)=>{
 const accepted=rows.filter(row=>i!==19||fixed.has(canonical(row.cells))),bits=Buffer.alloc(Math.ceil(old[i].domain/8));
 for(const {id} of accepted){const j=id-1;bits[j>>3]|=1<<(j&7);}
 counts.push(accepted.length);return [i,accepted.length,bits.toString('base64')];});
if(JSON.stringify(domains)!==JSON.stringify(expect.accepted_original_signed_domains)||counts.reduce((a,b)=>a+b,0)!==expect.retained)throw Error('signed original membership or cardinality differs');
console.log(JSON.stringify({primary:k,verified_counts:counts,total:expect.retained,original:60185}));
