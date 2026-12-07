import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const base=path.resolve(path.dirname(fileURLToPath(import.meta.url)));
let corpus=base;
while(path.basename(corpus)!=='positive-323'){const next=path.dirname(corpus);if(next===corpus)throw Error('run inside the specimen 323 archive');corpus=next}
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const sha256=b=>createHash('sha256').update(b).digest('hex');
const N=2187;
const tile=new Uint16Array(81*81);
for(let i=0;i<81;i++)for(let j=0;j<81;j++)for(const k of [1,3,9,27])tile[81*i+j]+=(Math.floor(i/k)+Math.floor(j/k))%3*k;
const add=(i,j)=>tile[i%81*81+j%81]+81*tile[Math.floor(i/81)*81+Math.floor(j/81)];
const neg=Array.from({length:N},(_,i)=>add(i,i));
const sub=(x,y)=>add(x,neg[y]);
const rep=x=>Math.min(x,neg[x]);
const fam=(d,s)=>Math.min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s;
function original(sample){let out=new Map([[1,0]]);for(const triple of sample.specification){const ps=triple.map((i,j)=>3*parseInt(sample.rows[i].join(''),3)+(sample.phases[i]+Number(j===2))%3),s=ps.reduce(add,0);for(let j=0;j<3;j++)for(let k=0;k<j;k++){let d=rep(sub(ps[j],ps[k]));if(out.has(d)&&out.get(d)!==s)throw Error('root mismatch');out.set(d,s)}}if(out.size!==109)throw Error('root count');return out}
const b64out=bytes=>Buffer.from(bytes).toString('base64');
function makeHullSearch(row,base,absolute,known,cache){
 const inside=[];for(let x=0;x<N;x++)if(row[x]===1)inside.push(x);if(inside.length>27)throw Error('initial plane exceeds 27');
 const pairs=new Map,baseSign=new Int16Array(N).fill(-1);for(let [d,t] of base)baseSign[d]=t;
 const axes=[],candidates=new Set;for(let i=0;i<inside.length;i++)for(let j=0;j<i;j++){
  const x=inside[i],y=inside[j],a=rep(sub(x,y)),s=baseSign[a];
  if(s>=0){if(!inside.includes(sub(s,add(x,y))))throw Error('bare positive set not initially closed');continue}
  if(!pairs.has(a)){pairs.set(a,[]);axes.push(a)}pairs.get(a).push(x,y);
 }
 const allowed=(d,s)=>!((absolute[(N*d+s)>>3]>>((N*d+s)&7))&1)&&(baseSign[d]<0||baseSign[d]===s);
 for(const d of axes){if(!cache.has(d)){const out=[];for(let s=0;s<N;s++){if(s===d||s===neg[d])continue;const a=rep(add(d,s)),b=rep(sub(d,s)),h=Math.min(d,a,b)*N+s;if(allowed(d,s)&&allowed(a,s)&&allowed(b,s))out.push(h)}cache.set(d,out)}for(const h of cache.get(d))if(!known.has(h))candidates.add(h)}
 const visited=new Uint32Array(N),parent=new Int16Array(N),left=new Uint16Array(28),right=new Uint16Array(28),val=new Uint16Array(28),members=new Uint16Array(28);
 members.set(inside);let epoch=0;const index=new Map;let excess=0,exterior=0,totalSteps=0;
 function test(h){
  epoch++;let a=Math.floor(h/N),t=h%N,u=rep(add(a,t)),v=rep(sub(a,t)),n=inside.length,steps=0,kind=0,end=-1;
  const write=(x,y,s)=>{
    const z=sub(s,add(x,y));
    if(row[z]===1||visited[z]===epoch)return;
    visited[z]=epoch;parent[z]=steps;left[steps]=x;right[steps]=y;val[steps]=z;steps++;
    members[n++]=z;
    if(row[z]===2){kind=1;end=z}
    else if(n>=28)kind=2;
  };
  for(let d of new Set([a,u,v])){let v=pairs.get(d);if(v)for(let i=0;i<v.length&&!kind;i+=2)write(v[i],v[i+1],t);if(kind)break}
  for(let i=inside.length;i<n&&!kind;i++)for(let j=0;j<i&&!kind;j++){let x=members[i],y=members[j],d=rep(sub(x,y));let s=baseSign[d];if(s<0&&(d===a||d===u||d===v))s=t;if(s>=0)write(x,y,s)}
  if(!kind)return null;const used=new Set,orig=new Set;
  function visit(z){if(row[z]===1){orig.add(z);return}let e=parent[z];if(visited[z]!==epoch)throw Error('absent positive point');if(used.has(e))return;used.add(e);visit(left[e]);visit(right[e]);}
  if(kind===1)visit(end);else for(let i=0;i<28;i++)visit(members[i]);
  let joins=[...used].sort((a,b)=>a-b).map(k=>[left[k],right[k],val[k]]),root=[...orig].sort((a,b)=>a-b);
  return {kind,seed:root,joins,end};
 }
 const raw=[];let last=0;function put(k){while(k>=128){raw.push(128|k%128);k=Math.floor(k/128)}raw.push(k)}
 for(let h of [...candidates].sort((a,b)=>a-b)){let r=test(h);if(!r)continue;index.set(h,1);put(h-last);last=h;put(r.kind);put(r.seed.length);r.seed.forEach(put);put(r.joins.length);for(let j of r.joins)j.forEach(put);if(r.kind===1){put(r.end);exterior++}else excess++;totalSteps+=r.joins.length}
 const bytes=Uint8Array.from(raw);
 return {keys:[...index.keys()],receipt:{initial_sha256:sha256(row),candidate_count:candidates.size,excluded:index.size,old_exterior:exterior,at_least_28:excess,successful_joins:totalSteps,witness_encoding:'All numbers unsigned LEB128. Sorted family delta, terminal type 1 for an originally exterior point or 2 for 28 true labels, number of original positive seeds, seeds, number of positive joins, triples (positive x, positive y, deduced z), followed only for type 1 by the final exterior point.',proof_sha256:sha256(bytes),proof_data:b64out(bytes)}};
}

export {N, add, sub, rep, neg, original, makeHullSearch, sha256};

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
const [firstText,lastText,initialKeys,output,skipText='']=process.argv.slice(2);
const first=Number(firstText),last=Number(lastText);
if(!Number.isInteger(first)||!Number.isInteger(last)||first<0||last>=3481||first>last||!initialKeys||!output)
  throw Error('usage: node positive-bare-search.mjs FIRST LAST earlier-keys.json output.json [comma-separated-prechecked-marks]');
const skip=new Set(skipText?skipText.split(',').map(Number):[]);
if([...skip].some(k=>!Number.isInteger(k)||k<0||k>=3481))throw Error('invalid previously proven marker');
const old=read(path.join(corpus,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json'));
const mask=inflateSync(Buffer.from(old.bitmask_zlib_base64,'base64'));
if(sha256(mask)!=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584')throw Error('immutable base mask digest');
const promoted=read(path.join(base,'absolute-bare-47-families.json'));
for(const proof of promoted.proofs)for(const a of new Set(proof.hypothetical_orbit)){
  const j=a*N+proof.total;if(mask[j>>3]&(1<<(j&7)))throw Error('duplicate prior');mask[j>>3]|=1<<(j&7);
}
if(sha256(mask)!=='09380d3bca1edbc6da229da7e50cc64e85ac5dc0b36656932df348e70a6a855f')throw Error('wrong updated bare signed mask');
const provided=read(initialKeys);
if(!Array.isArray(provided)||provided.some(h=>!Number.isSafeInteger(h)||h<=0||h>=N*N)||new Set(provided).size!==provided.length)throw Error('invalid earlier signed family list');
const known=new Set(provided),native=original(read(path.join(corpus,'short-domain/direct-census.json')).sample_record);
const overlay=read(path.join(corpus,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
const blocks=new Map,cache=new Map,packets=[],newKeys=[];
for(let f=first;f<=last;f++){
  if(skip.has(f))continue;
  const start=[0,1150,2300,3450].filter(x=>x<=f).pop();
  if(!blocks.has(start)){
    const o=read(path.join(corpus,'short-domain','bare-physical-flags-'+start+'.json')),data=inflateSync(Buffer.from(o.flags_zlib_base64,'base64'));
    if(o.plane_start!==start||data.length!==o.planes*N||sha256(data)!==o.sha256)throw Error('original flag source digest');blocks.set(start,data);
  }
  const row=Uint8Array.from(blocks.get(start).subarray((f-start)*N,(f-start+1)*N));
  for(const j of overlay.new_exterior_indices)if(Math.floor(j/N)===f){if(row[j%N])throw Error('invalid exterior overlay');row[j%N]=2;}
  const checked=makeHullSearch(row,native,mask,known,cache);
  checked.receipt.mark=f;packets.push(checked.receipt);
  for(const h of checked.keys){known.add(h);newKeys.push(h)}
}
const result={scope:'specimen-323-bare-positive-hulls',first,last,earlier_count:provided.length,skip:[...skip],new_keys:newKeys.sort((a,b)=>a-b),packets};
fs.writeFileSync(output,JSON.stringify(result)+'\n',{flag:'wx'});
}
