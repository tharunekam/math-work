import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { inflateSync } from 'node:zlib';

const root = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native';
const source = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required';
function read(ref, path) {
  return JSON.parse(execFileSync('git', ['show', ref + ':' + path], {maxBuffer:16*1024*1024}));
}
function hash(data) { return createHash('sha256').update(data).digest('hex'); }
function check(value, message) { if (!value) throw Error(message); }
function inflate(s,n) {
  const b = Uint8Array.from(inflateSync(Buffer.from(s, 'base64')));
  check(b.length === n, 'inflated size'); return b;
}
function reader(base64) {
  const buf = Buffer.from(base64, 'base64'); let at = 0;
  return { uint() { let n=0, shift=0; for (;;) {
      check(at < buf.length && shift < 35, 'unsigned LEB128');
      const b=buf[at++]; n+=(b&127)*2**shift; if(b<128)return n; shift+=7;
  } }, ended(){return at===buf.length;}, raw:buf };
}
function nativeLedger(inf,j){const b=inf(j.grouped_zlib_base64,j.grouped_bytes),d=new DataView(b.buffer);let p=0;const u=()=>b[p++],h=()=>{let v=d.getUint16(p,true);p+=2;return v;},w=()=>{let v=d.getUint32(p,true);p+=4;return v;};let neg=new Uint16Array(2187);for(let i=1;i<2187;i++)neg[i]=(3-i%3)%3+3*neg[i/3|0];let groups=[];for(let s=0;s<36;s++){if(u()!==s)throw Error('support');let ng=h(),rows=[];for(let k=0;k<ng;k++){let axes=Array.from({length:13},h),nr=h();for(let i=0;i<nr;i++){let id=h(),v=[0,...Array.from({length:3},()=>{let x=u();return (x&16?neg[axes[x&15]]:axes[x&15]);})],mask=w();let signs=axes.map((a,i)=>[a,v[(mask>>>(2*i))&3]]);let cells=[];for(let t of v.slice(1)){let a=Math.min(...signs.filter(q=>q[1]===t).map(q=>q[0]));cells.push(a*2187+t);}for(let [a,t] of signs)if(!t)cells.push(2187*a);if(cells.length!==7)throw Error('row width');rows.push({s,id,signs,cells});}}rows.sort((a,b)=>a.id-b.id);if(rows.length!==j.support_counts[s])throw Error('wrong population');groups.push(rows);}if(p!==b.length)throw Error('input suffix');return groups;}


function conditionalUpdate(groups,domain,absBytes,f55,edges,polar,decode){
 const N=2187,neg=new Uint16Array(N);for(let i=1;i<N;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;function add(a,b){let x=0;for(let p=1;p<N;p*=3){x+=p*((a+b)%3);a=Math.floor(a/3);b=Math.floor(b/3);}return x;}const rep=x=>Math.min(x,neg[x]);function orbit(k){let t=k%N,d=(k-t)/N;return t?[d,rep(add(d,t)),rep(add(d,neg[t]))].map(x=>N*x+t):[k];}
 const initial=new Set([N,...groups.map(g=>g[0].cells.find(k=>g.every(r=>r.cells.includes(k))))]);const allNative=new Set(groups.flat().flatMap(r=>r.cells).filter(k=>!initial.has(k)&&k%N));
 const outputs=[];for(let world=0;world<2;world++){let denied=new Map,live=groups.map((g,s)=>g.filter(r=>{let k=s*8192+r.id;return (domain[world][k>>3]>>(k&7))&1;})),start=live.reduce((a,g)=>a+g.length,0);if(start!==f55.current_domain_sizes[world])throw Error('bad world');const old=new Set(decode(f55.conditional_keys_delta_LEB128)),positive=new Set(initial);let reasons=[],removed=[],round=0,again=true;const forbidden=k=>old.has(k)||denied.has(k)||!!(absBytes[k>>3]&(1<<(k%8)));const reject=(k,why)=>{if(!forbidden(k)){denied.set(k,why);again=true;}};while(again){again=false;round++;for(let g of live){if(!g.length)throw Error('empty');for(let k of g[0].cells)if(g.every(r=>r.cells.includes(k)))positive.add(k);}for(let [a,b] of polar){if(positive.has(a))reject(b,['binary',a]);if(positive.has(b))reject(a,['binary',b]);}for(let [a,z] of edges){let t=z.find(forbidden);if(t!==undefined)reject(a,['implies',t]);}for(let k of positive)if(forbidden(k))throw Error('entire native condition contradicted '+k);
 live=live.map((g,s)=>g.filter(r=>{let d=r.cells.find(forbidden);if(d===undefined)return true;removed.push([s,r.id,d,round]);again=true;return false;}));let active=new Set(live.flat().flatMap(r=>r.cells));for(let k of allNative)if(!active.has(k))reject(k,['no-compulsory-carrier']);}outputs.push({start,counts:live.map(g=>g.length),newly_removed:removed,forbidden:[...denied].sort((a,b)=>a[0]-b[0]),positive:[...positive].sort((a,b)=>a-b)});}
 let b=new Map(outputs[1].forbidden),shared=outputs[0].forbidden.filter(e=>b.has(e[0])).map(e=>e[0]);return {outputs,common:shared};}
function maskNew(u,keys,sha){let n=2187,neg=new Uint16Array(n);for(let i=1;i<n;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let k=0;for(let p=1;p<n;p*=3){k+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return k;};for(let k of keys){let t=k%n,d=(k-t)/n;for(let x of new Set([d,Math.min(add(d,t),neg[add(d,t)]),Math.min(add(d,neg[t]),neg[add(d,neg[t])])])){let i=x*n+t;u[i>>3]|=1<<(i%8);}}let count=0;for(let b of u)for(;b;b&=b-1)count++;return[count,sha(u)];}

const pack=read('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',root+'/native-59984-physical.json');
const dead=read('ccd7b49f4d78f60e9d5cfccf34991914269bb360',root+'/native-59959-horn.json');
const raw=inflate(pack.grouped_zlib_base64,pack.grouped_bytes);check(hash(raw)===pack.grouped_sha256,'native ledger digest');
const eliminated=new Set(dead.rows.map(o=>8192*o.native[0]+o.native[1]).concat([19*8192+2815,19*8192+4225]));
const domains=nativeLedger(inflate,pack).map(g=>g.filter(r=>!eliminated.has(8192*r.s+r.id)));
check(domains.flat().length===59959,'native roster');
const previous=read('a8a89875d174488edeca65a5d99fa4778a430529',root+'/root-246581/second-family-native-252.json');
const worldMasks=previous.output_bitmaps.map(r=>{const m=Buffer.from(r.raw_base64,'base64');check(hash(m)===r.raw_sha256,'world bitmap');return m;});
const horn=read('550ff54654db96f02b74516b899959bb5af7ab8b',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json").edges;
function subset(s){const r=reader(s),z=[];let k=0;while(!r.ended())z.push(k+=r.uint());return z;}
const archive=read('382ba4261252028ec3734abd5cea05ceec0b057a',root+'/carrier-655-634/canonical-97726.json');
const r=reader(archive.leb128_base64),pairs=[];let a=0,b=0;
while(!r.ended()){const d=r.uint();a+=d;b=(d?0:b)+r.uint();pairs.push([a,b]);}
const rawPairs=Buffer.alloc(8*pairs.length);pairs.forEach(([x,y],i)=>{rawPairs.writeUInt32LE(x,8*i);rawPairs.writeUInt32LE(y,8*i+4);});
check(hash(rawPairs)===archive.raw_pairs_LE_u32_sha256,'binary identity');
for(const [ref,file,target,size] of [
 ['8a3c2999e9611d981071701332440a13815ed1f0',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/absolute-complete-3481.json",'38d35d8e3adb651f18279f06bd3266794cc5d4a327f5afa3138e8a0fbba3c4f0',123],
 ['424e165291fab086de291b57383dd1ca6203f8e2',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/conditional-positive-census/complete-unreserved.json",'5db6278c9aac3569f322af09b9103f9800e7bc71d8e20f33b7b7433e309ddf0b',673]]){
 const record=read(ref,file),bits=inflate(record.bitmask_zlib_base64,record.uncompressed_bytes);
 check(hash(bits)===record.bitmask_sha256,'signed input cube');
 const result=conditionalUpdate(domains,worldMasks,bits,previous,horn,pairs,subset);
 check(result.common.length===size,'new joint families');
 const [count,digest]=maskNew(bits,subset(previous.conditional_keys_delta_LEB128).concat(result.common),hash);
 check(digest===target,'final signed cubes');
 console.log(JSON.stringify({base:ref,count,digest,common:result.common,support_sizes:result.outputs.map(x=>x.counts)}));
}
