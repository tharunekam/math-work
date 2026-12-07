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


function projectAbs(H,rec,edges){const N=2187,bits=H.inf(rec.bitmask_zlib_base64,rec.uncompressed_bytes);if(H.sha(bits)!==rec.bitmask_sha256)throw Error('authoritative signed bitset');const neg=new Uint16Array(N);for(let i=1;i<N;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let q=0;for(let p=1;p<N;p*=3){q+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return q;},rep=x=>Math.min(x,neg[x]),test=k=>(bits[k>>3]>>(k%8))&1;const apply=k=>{let t=k%N,d=(k-t)/N;for(let x of new Set([d,rep(add(d,t)),rep(add(d,neg[t]))])){let j=x*N+t;bits[j>>3]|=1<<(j%8);}};let prior=H.g.map(g=>g[0].cells.find(x=>g.every(r=>r.cells.includes(x)))),nonshorts=new Set(H.g.flat().flatMap(r=>r.cells).filter(k=>k%N&&!prior.includes(k)));let G=H.g,deaths=[],lost=[],back=[],round=0,change=true;while(change){round++;change=false;G=G.map(g=>g.filter(r=>{let k=r.cells.find(test);if(k!==undefined){deaths.push([r.s,r.id,k,round]);return false;}return true;}));if(G.some(g=>!g.length))throw Error('entire mark');let remain=new Set(G.flat().flatMap(r=>r.cells));for(let k of nonshorts)if(!remain.has(k)&&!test(k)){lost.push([k,round]);apply(k);change=true;}for(let [k,con] of edges){if(test(k))continue;let t=con.find(test);if(t!==undefined){back.push([k,t,round]);apply(k);change=true;}}}let count=0;for(let b of bits)for(;b;b&=b-1)count++;return{deaths,lost,back,counts:G.map(g=>g.length),final_signed_count:count,sha256:H.sha(bits)};}
const index=read('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',root+'/native-59984-physical.json');
const dead=read('ccd7b49f4d78f60e9d5cfccf34991914269bb360',root+'/native-59959-horn.json');
const removed=new Set(dead.rows.map(r=>8192*r.native[0]+r.native[1]).concat([19*8192+2815,19*8192+4225]));
const groups=nativeLedger(inflate,index).map(g=>g.filter(r=>!removed.has(r.s*8192+r.id)));
check(groups.flat().length===59959,'input row count');
const bare=read('be5e5021da4034a7a167e0ed5b0e0e53bcedba41',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/translated-singletons/absolute-654441.json");
const horn=read('550ff54654db96f02b74516b899959bb5af7ab8b',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json").edges;
const verdict=projectAbs({g:groups,inf:inflate,sha:hash},bare,horn);
check(verdict.deaths.length===38 && verdict.final_signed_count===654453 &&
  verdict.sha256==='1b01a2f71ae4a4dd7a26c3ce4f35c5a482619706ff1f7b42e7568e43af0edcc8','complete absolute projection');
console.log(JSON.stringify(verdict));
