// Cold replay of the 529 conditional pairs. Run beside the pinned short-domain corpus.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {inflateSync} from 'node:zlib';
import {testTwoHosts} from './test-two-host-pencils.mjs';
import {verifyTwoHostPencil} from './verify-two-host-pencil.mjs';

const here=dirname(fileURLToPath(import.meta.url));
const read=name=>JSON.parse(readFileSync(join(here,name),'utf8'));
const decode=b=>inflateSync(Buffer.from(b,'base64'));
const sha=b=>createHash('sha256').update(b).digest('hex');
const verifySearch=process.argv.includes('--search');
const data=read('signed850-complete-double-pencil.json'),horn=read('signed1834-saturated-affine-horn.json');
const raw=decode(data.rows_zlib_base64);assert.equal(sha(raw),data.rows_sha256);
const rows=JSON.parse(raw);assert.equal(rows.length,529);
const N=2187,A=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);
for(let x=0;x<N;x++)for(let y=0;y<N;y++)A[x*N+y]=(x+y)%3+3*A[(x/3|0)*N+(y/3|0)];
const add=(x,y)=>A[x*N+y];for(let d=0;d<N;d++){opp[d]=add(d,d);rep[d]=Math.min(d,opp[d]);}
const sub=(x,y)=>add(x,opp[y]),native=new Int16Array(N).fill(-1);
const root=read('direct-census.json').sample_record;native[1]=native[2]=0;
for(const tri of root.specification){
 const X=tri.map((j,i)=>3*root.rows[j].reduce((x,v)=>3*x+v,0)+(root.phases[j]+Number(i===2))%3);
 const t=add(X[0],add(X[1],X[2]));for(const x of X)for(const y of X)if(x!==y)native[sub(x,y)]=t;
}
const profiles=new Map(),lookup=new Map(read('vector-1297-rare-models.json').filter(m=>m.t===1834).map(m=>[m.template,m.table]));
for(const model of horn.models){
 const k=model.template,flags=Buffer.alloc(3481*N);
 for(const start of [0,1161,2322]){
  const obj=read('signed1834-plane-flags-'+k+'-'+start+'.json'),bytes=decode(obj.flags_zlib_base64);
  assert.equal(sha(bytes),obj.sha256);bytes.copy(flags,start*N);
 }
 const old=read('signed1834-'+k+'-full-45-mask.json');
 const mm=decode(model.mask.z);assert.equal(sha(mm),model.mask.sha);
 profiles.set(k,{flags,negatives:mm,candidates:new Set(),remaining:new Set(),hole:new Set()});
 assert.equal(sha(flags),k===1857?'f9374338630ddbb34d71b834f118d86b3ae6b105928604b9bb33c68072bcd390':'c231de2bdfab08c8a1a8ac62db55ec0f0b028d735dedb3d562ef59bc5522445c');
 assert.equal(old.template,k);
}
const initial=new Map(data.direct_signed_rejections),proofs=new Map(data.capacity_obstructions),bounded=new Map(data.bounded_passes);
let steps=0,open=0;
for(let i=0;i<rows.length;i++){
 const m=rows[i],p=profiles.get(m.prior);
 const hits=m.table.filter(([d,t])=>{const q=d*N+t;return p.negatives[q>>3]>>(q&7)&1;});
 for(const[d,t]of m.table)if(t)p.candidates.add(d*N+t);
 if(hits.length){assert.deepEqual(hits,initial.get(i));assert(!proofs.has(i)&&!bounded.has(i));continue;}
 assert(!initial.has(i));
 const arg={N,add,sub,opp,rep,native,flags:p.flags,primary:lookup.get(m.prior),secondary:m.table,extra:[[1322,0],[271,850],[1121,850],[1308,850]]};
 const witness=proofs.get(i)||bounded.get(i);assert(witness);
 if(verifySearch)assert.deepEqual(JSON.stringify(testTwoHosts(arg)),JSON.stringify(witness));
 if(proofs.has(i)){steps+=verifyTwoHostPencil({...arg,witness});continue;}
 assert.equal(witness.reason,'bounded');
 const signed=Int16Array.from(native);
 for(const[d,t]of [...arg.primary,...arg.secondary,...arg.extra])signed[d]=signed[opp[d]]=t;
 const types=new Set();
 for(let d=1;d<N;d++)if(rep[d]===d&&signed[d]>=0){const t=signed[d],a=t?Math.min(d,rep[add(d,t)],rep[sub(d,t)]):d;types.add(a*N+t);}
 assert.equal(witness.examined_pencils,types.size);
 open++;p.hole.add(m.t850);for(const[d,t]of m.table)if(t)p.remaining.add(d*N+t);
}
assert.equal(open,233);assert.equal(steps,4045);
const fixed=[271,850,1121,1308],lines=new Map();
for(const d of fixed)for(let a=1;a<N;a++)if(a===rep[a]&&a!==d){const L=[d,a,rep[add(d,a)],rep[sub(d,a)]].sort((x,y)=>x-y);lines.set(L.join(),L);}
assert.equal(lines.size,1453);
const out=Buffer.alloc(597872);
for(const L of lines.values())for(const hole of L)for(const t of [hole,opp[hole]]){
 const arms=L.filter(a=>a!==hole);let eligible=false,represented=false;
 for(const p of profiles.values()){
  const current=p.remaining.has(arms[0]*N+t),old=p.candidates.has(arms[0]*N+t);
  if(!old||arms.some(d=>p.negatives[(d*N+t)>>3]>>((d*N+t)&7)&1)){assert(!current);continue;}
  eligible=true;represented||=current;
 }
 if(eligible&&!represented)for(const d of arms){const i=d*N+t;out[i>>3]|=1<<(i&7);}
}
assert.equal(sha(out),data.projected_signed_delta.raw_sha256);
assert.deepEqual(out,decode(data.projected_signed_delta.bitmask_zlib_base64));
assert.equal(new Set([...profiles.values()].flatMap(p=>[...p.hole])).size,77);
console.log(JSON.stringify({signed_excluded:initial.size,physically_excluded:proofs.size,physical_joins:steps,remaining:open,D850_options:77,projection_sha256:sha(out),rescreened:verifySearch}));
