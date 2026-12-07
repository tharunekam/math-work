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


function maskNew(u,keys,sha){let n=2187,neg=new Uint16Array(n);for(let i=1;i<n;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let k=0;for(let p=1;p<n;p*=3){k+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return k;};for(let k of keys){let t=k%n,d=(k-t)/n;for(let x of new Set([d,Math.min(add(d,t),neg[add(d,t)]),Math.min(add(d,neg[t]),neg[add(d,neg[t])])])){let i=x*n+t;u[i>>3]|=1<<(i%8);}}let count=0;for(let b of u)for(;b;b&=b-1)count++;return[count,sha(u)];}


function projectAbs(H,rec,edges){const N=2187,bits=H.inf(rec.bitmask_zlib_base64,rec.uncompressed_bytes);if(H.sha(bits)!==rec.bitmask_sha256)throw Error('authoritative signed bitset');const neg=new Uint16Array(N);for(let i=1;i<N;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let q=0;for(let p=1;p<N;p*=3){q+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return q;},rep=x=>Math.min(x,neg[x]),test=k=>(bits[k>>3]>>(k%8))&1;const apply=k=>{let t=k%N,d=(k-t)/N;for(let x of new Set([d,rep(add(d,t)),rep(add(d,neg[t]))])){let j=x*N+t;bits[j>>3]|=1<<(j%8);}};let prior=H.g.map(g=>g[0].cells.find(x=>g.every(r=>r.cells.includes(x)))),nonshorts=new Set(H.g.flat().flatMap(r=>r.cells).filter(k=>k%N&&!prior.includes(k)));let G=H.g,deaths=[],lost=[],back=[],round=0,change=true;while(change){round++;change=false;G=G.map(g=>g.filter(r=>{let k=r.cells.find(test);if(k!==undefined){deaths.push([r.s,r.id,k,round]);return false;}return true;}));if(G.some(g=>!g.length))throw Error('entire mark');let remain=new Set(G.flat().flatMap(r=>r.cells));for(let k of nonshorts)if(!remain.has(k)&&!test(k)){lost.push([k,round]);apply(k);change=true;}for(let [k,con] of edges){if(test(k))continue;let t=con.find(test);if(t!==undefined){back.push([k,t,round]);apply(k);change=true;}}}let count=0;for(let b of bits)for(;b;b&=b-1)count++;return{deaths,lost,back,counts:G.map(g=>g.length),final_signed_count:count,sha256:H.sha(bits)};}

const index=read('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',root+'/native-59984-physical.json');
const initial=read('ccd7b49f4d78f60e9d5cfccf34991914269bb360',root+'/native-59959-horn.json');
const later=read('cd89ef6216ab598dcabeb298ff5f6ba5c3f89822',root+'/carrier-655-634/absolute-654453.json');
const ids=initial.rows.map(r=>r.native).concat([[19,2815],[19,4225]],later.deaths.map(r=>r.slice(0,2)));
const skip=new Set(ids.map(([s,id])=>8192*s+id));
const groups=nativeLedger(inflate,index).map(g=>g.filter(r=>!skip.has(8192*r.s+r.id)));
const source=read('5c9cf5cea52a1eae57a0d401018baf9aa61eb31e',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/translated-singletons/absolute-659640.json");
const horn=read('550ff54654db96f02b74516b899959bb5af7ab8b',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json");
const saved=read('4e8c523f7a07d2b1f8d9ab0001c6f2568cf9e3a1',root+'/carrier-655-634/absolute-659652.json');
check(groups.flat().length===59921,'domain');
const v=projectAbs({g:groups,inf:inflate,sha:hash},source,horn.edges);
for(const key of ['deaths','counts','lost','back','sha256','final_signed_count']){
  check(JSON.stringify(v[key])===JSON.stringify(saved[key]),'aggregate '+key);
}
const bits=inflate(source.bitmask_zlib_base64,source.uncompressed_bytes);
const cited=new Set(v.deaths.map(([s,id])=>8192*s+id));
for(const mark of groups){
  for(const row of mark){
    const collides=row.signs.some(([d,t])=>{const k=2187*d+t;return bits[k>>3]&(1<<(k%8));});
    check(collides===cited.has(row.s*8192+row.id),'cell by cell');
  }
}
for(const [k,_,w] of saved.unique_witnesses){
  const donors=groups.flat().filter(r=>r.cells.includes(k)).map(r=>[r.s,r.id,r.cells.filter(t=>bits[t>>3]&(1<<(t%8)))]);
  check(donors.length===1 && donors[0][2].length>0 && JSON.stringify(donors)===JSON.stringify(w),'sole carrier');
}
const [count,digest]=maskNew(bits,v.lost.map(r=>r[0]),hash);
check(count===659652 && digest===saved.sha256 && hash(inflate(saved.bitmask_zlib_base64,saved.uncompressed_bytes))===digest,'full bitmap');
console.log(JSON.stringify({original_rows:59921,excluded:v.deaths.length,remaining:59793,additional_long_orbits:v.lost.length,count,digest}));
