// From a non-shallow W102 checkout: node verify-class-and-translated-companions.mjs
// Use --recompute to also reproduce both signed fixed points and the two translated stages.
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


function basicFilter(g,keys,removed,root=861356){const N=2187,ng=new Uint16Array(N);for(let i=1;i<N;i++)ng[i]=3*ng[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let u=0;for(let p=1;p<N;p*=3){u+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return u;},rep=x=>Math.min(x,ng[x]),geo=k=>{let t=k%N,d=(k-t)/N;return {d,t,arms:t?[d,rep(add(d,t)),rep(add(d,ng[t]))]:[d],hole:rep(t)};},live=g.map(G=>G.filter(r=>!removed.has(8192*r.s+r.id))),marks=g.map(G=>G[0].cells.find(k=>G.every(r=>r.cells.includes(k)))),fixed=new Map([[1,0]]),nativeAx=new Set,holes=new Map;for(let k of marks){let m=geo(k);for(let d of m.arms)fixed.set(d,m.t);for(let d of [...m.arms,m.hole])nativeAx.add(d);holes.set(m.hole,k);}let postings=new Map;for(let r of live.flat())for(let k of r.cells)if(k%N&&!marks.includes(k)){if(!postings.has(k))postings.set(k,[]);postings.get(k).push(r);}let roots=postings.get(root),world=roots.map(r=>{let tab=new Map(r.signs),zeros=[1,...r.signs.filter(x=>!x[1]).map(x=>x[0])],sec=new Set;for(let i=0;i<zeros.length;i++)for(let j=0;j<i;j++)for(let z of [add(zeros[i],zeros[j]),add(zeros[i],ng[zeros[j]])])sec.add(rep(z));return{r,tab,sec,zeros};});
 function meet(r,p){if(r===p)return true;if(r.s===p.s)return false;let C=r.signs.filter(([d])=>p.signs.some(([e])=>d===e));if(C.length>1||C.some(([d,t])=>t||p.signs.find(x=>x[0]===d)[1]))return false;let z=[...new Set([1,...r.signs.filter(x=>!x[1]).map(x=>x[0]),...p.signs.filter(x=>!x[1]).map(x=>x[0])])],S=new Set(z);for(let i=1;i<z.length;i++)for(let j=0;j<i;j++){if(S.has(rep(add(z[i],z[j])))||S.has(rep(add(z[i],ng[z[j]]))))return false;}return true;}
 let good=[],counts={},pairMemo=new Map;function deny(k){counts[k]=1+(counts[k]||0);}
 for(let k of keys){if(k===root||marks.includes(k)||k===N){deny('fixed');continue;}let m=geo(k);if(m.arms.some(a=>!a||fixed.has(a)&&fixed.get(a)!==m.t)||m.t&&(!m.hole||m.hole===1||holes.has(m.hole)&&holes.get(m.hole)!==k)||!m.t&&holes.has(m.d)){deny('original signed geometry');continue;}let native=m.t&&[...m.arms,m.hole].some(a=>nativeAx.has(a));if(native&&!postings.has(k)){deny('no original carrier');continue;}let candidates=[];for(let w of world){if(m.t?([...m.arms,m.hole].some(x=>w.tab.has(x))&&!w.r.cells.includes(k)):(w.tab.has(m.d)&&w.tab.get(m.d)!==0||w.sec.has(m.d)))continue;if(native){let found=postings.get(k).find(p=>{let key=w.r.id*400000+p.s*8192+p.id;if(!pairMemo.has(key))pairMemo.set(key,meet(w.r,p));return pairMemo.get(key);});if(!found)continue;candidates.push([w.r.id,found.s,found.id]);}else candidates.push([w.r.id]);}
 if(!candidates.length)deny('incompatible with all three donors');else good.push([k,candidates]);}
 return{accepted:good,excluded:counts};}
function mergeForReplay(K,equalities,F){
 const N=2187,slow=(a,b)=>{let c=0;for(let p=1;p<N;p*=3){c+=((a+b)%3)*p;a=Math.floor(a/3);b=Math.floor(b/3);}return c;};
 let P=K.slice();function root(x){while(P[x]!==x){x=P[x]=P[P[x]];}return x;}
 for(let [f,g,s,four]of equalities){if(new Set(four).size!==4)throw Error('not a four-point witness');const translate=Array.from({length:N},(_,y)=>slow(s,y));for(let x of four)if(F[f*N+x]!==1||F[g*N+translate.indexOf(x)]!==1)throw Error('four witnesses did not survive');
 for(let y=N-1;y>=0;y--){let a=root(f*N+translate[y]),b=root(g*N+y);if(a!==b)P[Math.max(a,b)]=Math.min(a,b);}
 }for(let i=P.length-1;i>=0;i--)P[i]=root(i);return P;
}
// Finite monotone saturation in both traversal orders can be checked directly.
// The caller supplies the archived minimum-representative map and protected point flags.
function fixedPointOnSignedMemberships(K,flags,R,excluded){const N=2187,neg=new Uint16Array(N),add=new Uint16Array(N*N);for(let a=0;a<N;a++){if(a)neg[a]=3*neg[Math.floor(a/3)]+(3-a%3)%3;for(let b=0;b<N;b++)add[N*a+b]=(a+b)%3+3*add[N*Math.floor(a/3)+Math.floor(b/3)];}const sum=(x,y)=>add[x*N+y],truth=new Uint8Array(K.length);for(let i=0;i<K.length;i++)if(flags[i]){if(truth[K[i]]&&truth[K[i]]!==flags[i])throw Error('inconsistent originals');truth[K[i]]=flags[i];}for(let i of excluded){if(truth[K[i]]===1)throw Error('invalid overlay');truth[K[i]]=2;}const laws=R.flatMap(([d,t])=>[[d,t],[neg[d],t]]),sweeps=[];let changes;do{changes=0;for(let f=3480;f>=0;f--){const off=N*f;for(let x=N-1;x>=0;x--)if(truth[K[off+x]]===1){for(let j=laws.length-1;j>=0;j--){let [d,t]=laws[j];let y=sum(x,d),z=sum(t,neg[sum(x,y)]),a=K[off+y],b=K[off+z],pa=truth[a],pb=truth[b];if(pa&&pb&&pa!==pb)throw Error('both polarities at '+f+','+x);if(pa&&!pb){truth[b]=pa;changes++;}else if(pb&&!pa){truth[a]=pb;changes++;}}}}sweeps.push(changes);if(sweeps.length>100)throw Error('too many sweeps');}while(changes);let material=new Uint8Array(K.length);for(let i=0;i<K.length;i++)material[i]=truth[K[i]];return{material,sweeps};}

function decodeLabels(shards,inflate,sha){let K=new Uint32Array(7612947);for(let i=0;i<K.length;i++)K[i]=i;let last=-1;for(let s of shards){let b=inflate(s.zlib_base64,s.uncompressed_bytes),offset=0,root=0;function read(){let k=0,m=1;for(;;){if(offset>=b.length)throw Error('missing byte');let x=b[offset++];k+=(x&127)*m;if(x<128)return k;m*=128;}}if(sha(b)!==s.uncompressed_sha256)throw Error('source shard');while(offset<b.length){root+=read();let c=read(),p=root;if(root<=last||K[root]!==root||!c)throw Error('invalid class');last=root;while(c--){p+=read();if(p>=K.length||p<=root||K[p]!==p)throw Error('invalid physical index');K[p]=root;}}}if(sha(new Uint8Array(K.buffer))!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')throw Error('unexpected physical partition');return K;}

const paths={"manifest":["d6251ffecd94f019b9adf77e07b5fc4aeaef88a6","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/manifest.json"],"cap":["25abd8ada7675dfb2a5eaaa7f30c52e95ba5efca","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-domain-7751.json"],"old":["6cf5752783d49f3250f61653cef16f02206ec5e9","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/three-host-30401.json"],"pack":["29404cd6ed5e1e34980068ddb9c6af26f12ac82e","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"],"dead":["ccd7b49f4d78f60e9d5cfccf34991914269bb360","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59959-horn.json"],"newDead":["cd89ef6216ab598dcabeb298ff5f6ba5c3f89822","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-654453.json"],"overlay":["4ce5ffc4c6e7b5269cca275a7d357322a0951f54","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json"],"d33":["e7609ceb943e6a0dd09dfa852ed470f15b2de339","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/singleton-closure-1660/conditional-only-versus-654441.json"],"d57":["82fab383bdcaab3436e4825b4af8b9c6728a1054","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/vector-1297-57-shared-pencil-mask.json"],"c1352":["c40f14dfc0a58461704dccf2946a32f274041a2a","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/global-membership-1352.json"],"c2971":["f0207a87b25c98a610bac85dd8e17b899dbd2c02","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/global-membership-2971.json"],"adj":["5810cab482ab8fd3f187c5dd9b5986b4500c9344","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/three-donor-old-binaries.json"]};
function get(k){return read(...paths[k]);}
const n=2187, base="research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323", here=root+'/root-861356/';
const up=get('dead'), down=get('newDead');
const retired=new Set(up.rows.map(r=>r.native).concat([[19,2815],[19,4225]],down.deaths.map(r=>r.slice(0,2))).map(([s,r])=>8192*s+r));
const G=nativeLedger(inflate,get('pack')).map(g=>g.filter(r=>!retired.has(8192*r.s+r.id)));
const donors=G[7].filter(r=>r.cells.includes(861356));check(donors.map(r=>r.id).join()==='1351,1352,2971','donor disjunction');
const baseFlags=new Uint8Array(n*3481);
for(const start of [0,1150,2300,3450]){
 const a=read('fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b',base+'/short-domain/bare-physical-flags-'+start+'.json');
 baseFlags.set(inflate(a.flags_zlib_base64,n*a.planes),n*start);
}
check(hash(baseFlags)==='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0','bare physical');
function unpack(b){
 const a=[];let d=0,t=0,m=1;for(const v of b){t+=(v&127)*m;if(v<128){a.push(d+=t);m=1;t=0;}else m*=128;}
 check(m===1,'truncated ULEB');return a;
}
const apply=(F,v,flag)=>{
 const bytes=inflate(v.zlib_base64,v.uncompressed_bytes??v.bytes);check(hash(bytes)===(v.raw_sha256??v.sha256),'diff hash');
 for(const i of unpack(bytes)){check(!F[i]&&i<F.length,'new physical cell');F[i]=flag;}
};
const oldStatus=[1352,2971].map(id=>{const F=baseFlags.slice(),j=get('c'+id);apply(F,j.new_interior,1);apply(F,j.new_exterior,2);check(hash(F)===j.complete_status_sha256,'fixed model');return F;});
const V=read('0ea88abbb9c5a53086a1ffadeb55b82f4056dbca',here+'translated-2971-physical.json');
const last=oldStatus[1].slice();apply(last,V.new_interior,1);apply(last,V.new_exterior,2);check(hash(last)===V.full_status_sha256,'final physical universe');
const plus=(a,b)=>{let v=0;for(let p=1;p<n;p*=3){v+=(a+b)%3*p;a=Math.floor(a/3);b=Math.floor(b/3);}return v;};
const opposite=a=>plus(a,a), axis=(a,b)=>{let d=plus(a,opposite(b));return Math.min(d,opposite(d));};
check([0,283,1187,2092].every(i=>oldStatus[1][99*n+i]===1)&&oldStatus[1][99*n+1565]===2&&plus(283,opposite(1187))===1565&&plus(1187,1187)===2092&&plus(1187,2092)===0,'translated P99 forces D1187=0');
if(process.argv.includes('--recompute')){
 const index=get('manifest'),K=decodeLabels(index.shards.map(s=>read(s.commit,root+'/bare-incidence-classes/'+s.file)),inflate,hash);
 const signs=new Map([[1,0]]);for(const m of G){const k=m[0].cells.find(k=>m.every(r=>r.cells.includes(k)));for(const [a,t]of m[0].signs)if(t===k%n)signs.set(a,t);}
 check(signs.size===109,'bare signed lines');let r2971;
 for(let i=0;i<2;i++){const R=new Map(signs);for(const [a,t]of donors[i+1].signs)R.set(a,t);
  const F=fixedPointOnSignedMemberships(K,baseFlags,[...R],get('overlay').new_exterior_indices).material;check(hash(F)===hash(oldStatus[i]),'physical fixed point');
  if(i===1){R.set(1187,0);r2971=R;}
 }
 const k1=mergeForReplay(K,V.stage_one,oldStatus[1]);const f1=fixedPointOnSignedMemberships(k1,oldStatus[1],[...r2971],[]).material;
 const k2=mergeForReplay(K,V.stage_two,f1);const f2=fixedPointOnSignedMemberships(k2,f1,[...r2971],[]).material;
 check(hash(f2)===V.full_status_sha256,'translated signed join fixed point');
}
const older=read('4e2bc89db67b5c7ddc8e13b072d5921ff6416b3d',here+'class-aware-11953.json');
const newest=read('89fcf4de162603ec0337523d5cdfe5c6fb772f10',here+'short1187-and-translates-3455.json');
const A=older.proof_parts.flatMap(s=>{
 const b=read(s.commit,s.path),u=Buffer.from(inflate(b.zlib_base64,b.raw_bytes));check(hash(u)===s.raw_sha256,'part hash');const rows=[];let i=0;
 while(i<u.length){const k=u.readUInt32LE(i);i+=4;const why=[];
  for(let j=0;j<2;j++){const t=u[i++];const a=[t];if(t===0)for(let l=0;l<4;l++){a.push(u.readUInt16LE(i));i+=2;}if(t===4){a.push(u.readUInt32LE(i));i+=4;}why.push(a);}
  rows.push([k,...why]);
 }check(rows.length===s.past-s.start,'part length');return rows;
});
const newbuf=inflate(newest.packed_json_zlib_base64,newest.wire_length);check(hash(newbuf)===newest.wire_sha256,'new packet');
const B=JSON.parse(Buffer.from(newbuf).toString('utf8'));
const D33=new Set(unpack(Buffer.from(get('d33').conditional_only_companions,'base64')));
const nm=get('cap'),cond=nm.native_domains.map(x=>Buffer.from(x.raw_native_36x8192_LSB_base64,'base64'));
const live=cond.map(mask=>new Set(G.flat().filter(r=>{let k=r.s*8192+r.id;return(mask[k>>3]>>(k%8))&1;}).flatMap(r=>r.cells)));
const prior=new Set(G.flat().flatMap(r=>r.cells)),graph=get('adj').positive_donor_neighbors;
const before57=get('d57'),D57=inflate(before57.bitmask_zlib_base64,Math.ceil(n*n/8));check(hash(D57)===before57.bitmask_sha256,'D57 hash');
const horn=new Map(read('550ff54654db96f02b74516b899959bb5af7ab8b',base+'/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json').edges);
const both=A.concat(B),sparse=both.filter(r=>r[1][0]===1||r[2][0]===1).map(r=>r[0]),choices=new Map(basicFilter(G,sparse,new Set()).accepted);
function verify(row,flags){
 const [k,...why]=row;check(D33.has(k),'first donor');for(let j=0;j<2;j++){const [t,f,x,y,z]=why[j],r=donors[j+1];
  switch(t){
   case 0:check(new Set([x,y,z]).size===3&&flags[j][f*n+x]===1&&flags[j][f*n+y]===1&&flags[j][f*n+z]===2,'signed witness');check(n*Math.min(axis(x,y),axis(x,z),axis(y,z))+plus(plus(x,y),z)===k,'label');break;
   case 1:check(!(choices.get(k)||[]).some(c=>c[0]===r.id),'geometry');break;
   case 2:check(j===0&&(D57[k>>3]&(1<<(k%8))),'D57');break;
   case 3:check((k%n!==0&&prior.has(k)&&!live[j+1].has(k))||r.cells.some(v=>(graph[v]||[]).includes(k))||(j===0&&(horn.get(k)||[]).some(v=>D57[v>>3]&(1<<(v%8)))),'native carrier or existing binary '+k+' '+r.id);break;
   default:throw Error('unexpected reason');
  }
 }
}
A.forEach(row=>verify(row,oldStatus));B.forEach(row=>verify(row,[oldStatus[0],last]));
const bare=read('4e8c523f7a07d2b1f8d9ab0001c6f2568cf9e3a1',root+'/carrier-655-634/absolute-659652.json'),bits=inflate(bare.bitmask_zlib_base64,bare.uncompressed_bytes);
check(hash(bits)===bare.sha256,'absolute');
const oldKeys=unpack(Buffer.from(get('old').key_differences_b64,'base64')).concat(unpack(Buffer.from(nm.key_differences_base64,'base64')));
const first=maskNew(bits,oldKeys.concat(A.map(a=>a[0])),hash);check(first[0]===808772&&first[1]===older.updated_qualified_signed_sha256,'11953');
const second=maskNew(bits,B.map(a=>a[0]),hash);check(second[0]===819127&&second[1]===newest.current_qualified_sha256,'3455');
console.log(JSON.stringify({originals:A.length,translated:B.length,physical_status_sha256:hash(last),qualified:second,deep:process.argv.includes('--recompute')}));
