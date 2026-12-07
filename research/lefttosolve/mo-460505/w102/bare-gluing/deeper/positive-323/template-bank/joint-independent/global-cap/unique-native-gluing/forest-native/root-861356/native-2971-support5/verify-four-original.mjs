// Obtain the input files from their source commits, or supply a directory of
// immutable source exports named SHA-basename or basename as the second argument.
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { inflateSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import { basename, join } from 'node:path';
const N=2187, L=3481*N;
const P='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const J=P+'/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native';
const input=JSON.parse(readFileSync(process.argv[2]||'four-original-signed-obstructions.json'));
const cache=process.argv[3];
function fetchJSON(pin,path){
 if(cache){for(const file of [join(cache,pin+'-'+basename(path)),join(cache,basename(path))])if(existsSync(file))return JSON.parse(readFileSync(file));}
 return JSON.parse(execFileSync('git',['show',pin+':'+path],{maxBuffer:16e6}));
}
const sha=x=>createHash('sha256').update(x).digest('hex');
const decode=(q,k)=>inflateSync(Buffer.from(q[k],'base64'));
const signed=fetchJSON(input.bare_signed_mask_commit,J+'/carrier-655-634/absolute-665319.json');
const mask=decode(signed,'bitmask_zlib_base64');assert.equal(sha(mask),'f7add9e888ea9c8575768e71e7d0d61d791e90c310f560ab0f33fdd2f2d71e29');
const dir=J+'/bare-incidence-classes/';
const manifest=fetchJSON(input.class_map_commit,dir+'manifest.json');
const K=new Uint32Array(L);for(let i=0;i<L;i++)K[i]=i;
for(const sh of manifest.shards){
 const f=fetchJSON(sh.commit,dir+sh.file),b=decode(f,'zlib_base64');assert.equal(sha(b),f.uncompressed_sha256);
 let p=0,head=0;
 const take=()=>{let x=0,n=1;for(;;){assert(p<b.length);const v=b[p++];x+=(v&127)*n;if(v<128)return x;n*=128;}};
 while(p<b.length){head+=take();const n=take();let i=head;for(let j=0;j<n;j++){i+=take();assert(i>head&&i<L&&K[i]===i);K[i]=head;}}
}
assert.equal(sha(new Uint8Array(K.buffer)),'00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981');
const F=new Uint8Array(L);
for(const start of [0,1150,2300,3450]){
 const f=fetchJSON(input.physical_flags_commit,P+'/short-domain/bare-physical-flags-'+start+'.json');
 F.set(decode(f,'flags_zlib_base64'),start*N);
}
assert.equal(sha(F),'ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0');
const rows=['010000','000010','211222','001000','100000','011111','000000','000100','000001'];
const phases=[2,2,0,2,0,1,0,0,1];
const triples='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split(' ');
const digits=x=>x.toString(3).padStart(7,'0').split('').map(Number);
const vec=(x,y,s)=>parseInt(digits(x).map((v,i)=>(v+s*digits(y)[i]+3)%3).join(''),3);
const neg=x=>vec(0,x,-1),axis=(x,y)=>{const a=vec(x,y,-1);return Math.min(a,neg(a));};
const sum=(x,y,z)=>vec(vec(x,y,1),z,1);
const key=(x,y,z)=>N*Math.min(axis(x,y),axis(y,z),axis(z,x))+sum(x,y,z);
const original=new Set([N]);
for(const mark of triples){const [a,b,c]=[...mark].map((i,j)=>3*parseInt(rows[i],3)+(phases[i]+Number(j===2))%3);original.add(key(a,b,c));}
assert.equal(original.size,37);
let transfers=0,flags=0;
for(const r of input.cases){
 const available=new Set([...original,...r.assumed_canonical_signed_keys]),seen=new Map;
 for(const [i,f,x,h,v]of r.physical_membership_inputs){
  assert.equal(i,f*N+x);assert.equal(K[i],h);assert.equal(F[i],v);if(v){assert.equal(v,seen.get(h)??v);seen.set(h,v);}flags++;
 }
 const status=(f,x)=>F[f*N+x]||seen.get(K[f*N+x])||0;
 for(const [f,x,y,z,k,v]of r.transfers_from_signed_joins){
  assert.equal(key(x,y,z),k);assert(available.has(k));assert.equal(new Set([x,y,z]).size,3);
  assert.equal(status(f,x),1);assert.equal(status(f,y),v);assert(v===1||v===2);
  assert(!status(f,z)||status(f,z)===v);seen.set(K[f*N+z],v);transfers++;
 }
 const t=r.contradiction;
 if(t.kind==='opposite-sides-of-line'){
  const {f,anchor:x,y,z,signed_key:k}=t;assert.equal(key(x,y,z),k);assert(available.has(k));assert.equal(status(f,x),1);assert.equal(status(f,y)+status(f,z),3);
 }else{
  const {left_fragment:f,right_fragment:g,right_shift:s,common_left:c,opposite:[p,x,q,y],noncollinear:n}=t;
  assert.equal(new Set(c).size,c.length);assert(c.length>=3);for(const x of c){assert.equal(status(f,x),1);assert.equal(status(g,vec(x,s,-1)),1);}
  assert.equal(status(p,x),1);assert.equal(status(q,y),2);assert((p===f&&q===g&&vec(x,s,-1)===y)||(p===g&&q===f&&vec(x,s,1)===y));
  if(c.length===3){assert.equal(n[0],'frozen bare-negative');const k=key(...c);assert.equal(n[1],k);assert(mask[k>>3]&(1<<(k&7)));}
 }
}
console.log(JSON.stringify({status:'passed',original_marked_lines:triples.length,original_primitive_signed_families:original.size,physical_entries:flags,recorded_transfers:transfers,independently_replayed:input.cases.map(x=>x.assumed_canonical_signed_keys),packet_sha256:sha(readFileSync(process.argv[2]||'four-original-signed-obstructions.json'))}));
