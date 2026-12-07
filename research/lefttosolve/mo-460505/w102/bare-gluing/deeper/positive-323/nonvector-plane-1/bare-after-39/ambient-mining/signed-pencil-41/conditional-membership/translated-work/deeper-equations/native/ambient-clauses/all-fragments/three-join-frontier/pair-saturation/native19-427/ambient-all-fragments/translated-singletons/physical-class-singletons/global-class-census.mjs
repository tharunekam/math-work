import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const here=path.dirname(fileURLToPath(import.meta.url));
let base=here;while(path.basename(base)!=='positive-323'){let up=path.dirname(base);if(up===base)throw Error('specimen directory missing');base=up;}
const dir=path.join(base,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes');
const read=f=>JSON.parse(fs.readFileSync(f,'utf8')),cache=new Map;
function load(k){if(cache.has(k))return cache.get(k);let v;if(k==='sample')v=read(path.join(base,'short-domain/direct-census.json')).sample_record;else if(k==='overlay')v=read(path.join(base,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));else if(k==='manifest')v=read(path.join(dir,'manifest.json'));else if(k.startsWith('raw'))v=read(path.join(base,'short-domain/bare-physical-flags-'+k.slice(3)+'.json'));else if(k.startsWith('classPart')){const m=load('manifest').shards.find(s=>s.index===Number(k.slice(9)));v=read(path.join(dir,m.file)).zlib_base64;}else throw Error('unknown archive '+k);cache.set(k,v);return v;}
const sha256=u=>createHash('sha256').update(u).digest('hex');
const inflateZlib=(v,n)=>{const r=inflateSync(Buffer.from(v,'base64'));if(r.length!==n)throw Error('invalid inflated byte length');return r;};

const N=2187;const tab=new Uint16Array(81*81);
for(let x=0;x<81;x++)for(let y=0;y<81;y++)for(let k of [1,3,9,27])tab[x*81+y]+=(Math.floor(x/k)+Math.floor(y/k))%3*k;
const add=(x,y)=>tab[(x%81)*81+y%81]+81*tab[Math.floor(x/81)*81+Math.floor(y/81)];
const neg=Array.from({length:N},(_,x)=>add(x,x));const sub=(x,y)=>add(x,neg[y]);const rep=x=>Math.min(x,neg[x]);const fam=(d,s)=>Math.min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s;
function original(sample){let b=new Map([[1,0]]);for(let t of sample.specification){const a=t.map((i,j)=>sample.rows[i].reduce((n,v)=>3*n+v,0)*3+(sample.phases[i]+Number(j===2))%3),s=a.reduce(add,0);for(let x of a)for(let y of a)if(x!==y){let d=rep(sub(x,y));if(b.has(d)&&b.get(d)!==s)throw Error('signed collision');b.set(d,s);}}if(b.size!==109)throw Error('base table');return b}
function physical(){const a=new Uint8Array(3481*N);for(let o of [0,1150,2300,3450]){let r=load('raw'+o),m=inflateZlib(r.flags_zlib_base64,r.planes*N);if(sha256(m)!==r.sha256)throw Error('physical shard');a.set(m,N*o)}let st=load('overlay');if(sha256(a)!==st.baseline_sha256)throw Error('baseline digest');for(let i of st.new_exterior_indices)a[i]=2;if(sha256(a)!==st.physical_sha256)throw Error('physical overlay');return a}

function classMap(){let meta=load('manifest'),K=Uint32Array.from({length:meta.physical_incidences},(_,i)=>i);
for(let piece of meta.shards){const bits=inflateZlib(load('classPart'+piece.index),piece.uncompressed_bytes);if(sha256(bits)!==piece.uncompressed_sha256)throw Error('class shard digest');let i=0,c=0,n=0,rep=0;function leb(){let v=0,m=1;for(;;){if(i>=bits.length||m>0x10000000)throw Error('truncated class varint');let x=bits[i++];v+=(x&127)*m;if(x<128)return v;m*=128}}
while(i<bits.length){rep+=leb();let k=leb(),j=rep;c++;for(let a=0;a<k;a++){j+=leb();if(j<=rep||j>=K.length||K[j]!==j)throw Error('class member');K[j]=rep;n++}}if(c!==piece.classes||n!==piece.nonrepresentatives)throw Error('class packet counts')}
if(sha256(new Uint8Array(K.buffer))!==meta.labels_u32le_sha256)throw Error('full class ledger');return K}
function solver(flags,K,base){
const M=flags.length,N=2187,F=M/N,neighbors=new Uint32Array(M),P=Array.from({length:F},()=>[]),pairs=Array.from({length:N},()=>[]);
for(let i=0;i<M;i++){const k=K[i];if(k>i||K[k]!==k||flags[i]!==flags[k])throw Error('class map mismatches physical flags');if(k!==i){neighbors[i]=neighbors[k];neighbors[k]=i}if(flags[i]===1)P[Math.floor(i/N)].push(i%N);}
for(let f=0;f<F;f++)for(let j=0;j<P[f].length;j++)for(let i=0;i<j;i++){let x=P[f][i],y=P[f][j],d=rep(sub(x,y));if(!base.has(d))pairs[d].push([f,x,y])}
function test(h,maxWrites=100000){const d=Math.floor(h/N),s=h%N,arms=new Set([d,rep(add(d,s)),rep(sub(d,s))]),D=new Map(base);
if(s===d||s===neg[d]||fam(d,s)!==h)throw Error('impossible proposed family');for(let a of arms){if(D.has(a)&&D.get(a)!==s)throw Error('prescribed conflict');D.set(a,s)}
let own=new Map,cl=new Set,queue=[],cur=0,extra=new Map,terminal=null;
function make(f,x,reason){if(terminal)return;let i=f*N+x;if(flags[i]===1||own.has(i))return;if(flags[i]===2){terminal={type:'original-exterior',vertex:i,reason};return}if(cl.has(K[i]))throw Error('incomplete positive class');cl.add(K[i]);
 function publish(j,why){if(terminal)return;if(flags[j]||own.has(j))throw Error('duplicate');own.set(j,why);queue.push(j);let g=Math.floor(j/N);if(!extra.has(g))extra.set(g,[]);const v=extra.get(g);v.push(j%N);
 if(P[g].length+v.length>=28)terminal={type:'28-inside',mark:g,vertices:[...P[g],...v].slice(0,28).map(x=>g*N+x)};else if(own.size>maxWrites)terminal={type:'budget'};}
 publish(i,reason);for(let k=K[i];!terminal;){if(k!==i)publish(k,['equivalent',i,K[i]]);if(!neighbors[k])break;k=neighbors[k];}}
function join(f,x,y){if(x===y)return;const d=rep(sub(x,y));if(D.has(d))make(f,sub(D.get(d),add(x,y)),['join',f*N+x,f*N+y]);}
for(let a of arms)for(let [f,x,y] of pairs[a]){if(terminal)break;join(f,x,y)}
while(!terminal&&cur<queue.length){let i=queue[cur++],f=Math.floor(i/N),x=i%N;for(let y of P[f]){if(terminal)break;join(f,x,y)}const v=extra.get(f);for(let j=0,end=v.length;j<end&&!terminal;j++)join(f,x,v[j]);}
let stats={initial_case:h,new_positive_classes:cl.size,new_positive_cells:own.size,affected_marks:extra.size,trigger_pairs:[...arms].reduce((n,a)=>n+pairs[a].length,0)};
if(!terminal)return {status:'positive fixed point',...stats,positive_by_mark:[...extra]};if(terminal.type==='budget')return {status:'bounded',...stats};
let trace=[],seen=new Set;function visit(i){if(seen.has(i))return;seen.add(i);if(flags[i]===1)trace.push([i,'original']);else deriv(i,own.get(i));}
function deriv(i,reason){if(!reason)throw Error('incomplete trace');visit(reason[1]);if(reason[0]==='join')visit(reason[2]);trace.push([i,...reason]);}
if(terminal.type==='original-exterior'){deriv(terminal.vertex,terminal.reason);delete terminal.reason}else terminal.vertices.forEach(visit);
return {status:'proven contradiction',...stats,terminal,trace}}
return {test,pairs,P};}
function auditProof(p,flags,K,sample){
 const q=2187,plus=(x,y)=>{let n=0;for(let w=1;w<q;w*=3)n+=(Math.floor(x/w)+Math.floor(y/w))%3*w;return n},negate=x=>plus(x,x),minus=(x,y)=>plus(x,negate(y)),axis=(x,y)=>Math.min(minus(x,y),minus(y,x));
 function req(x,m){if(!x)throw Error(m)}
 let D=new Map([[1,0]]);for(let t of sample.specification){let v=t.map((i,j)=>3*parseInt(sample.rows[i].join(''),3)+(sample.phases[i]+Number(j===2))%3),s=plus(v[0],plus(v[1],v[2]));for(let x of v)for(let y of v)if(x!==y){let a=axis(x,y);req(!D.has(a)||D.get(a)===s,'source signed');D.set(a,s)}}
 let d=Math.floor(p.initial_case/q),s=p.initial_case%q;for(let a of [d,axis(d,s),axis(d,negate(s))]){req(!D.has(a)||D.get(a)===s,'hypothesis');D.set(a,s)}
 let seen=new Set,eq=0,j=0,g=0;for(let [v,t,a,b] of p.trace){req(Number.isInteger(v)&&v>=0&&v<flags.length&&!seen.has(v),'unique physical vertex');if(t==='original'){req(flags[v]===1,'wrong raw flag');g++}
 else if(t==='equivalent'){req(seen.has(a)&&K[v]===K[a]&&K[v]===b,'invalid class transfer');eq++}
 else if(t==='join'){req(seen.has(a)&&seen.has(b)&&a!==b&&Math.floor(v/q)===Math.floor(a/q)&&Math.floor(v/q)===Math.floor(b/q),'invalid signed ancestors');let x=a%q,y=b%q,z=v%q,r=plus(x,plus(y,z));req(D.get(axis(x,y))===r&&D.get(axis(x,z))===r&&D.get(axis(y,z))===r,'invalid ternary line');j++}
 else throw Error('bad inference');seen.add(v)}
 let end=p.terminal;if(end.type==='original-exterior')req(seen.has(end.vertex)&&flags[end.vertex]===2,'terminal polarity');else req(end.type==='28-inside'&&new Set(end.vertices).size===28&&end.vertices.length===28&&end.vertices.every(y=>seen.has(y)&&Math.floor(y/q)===end.mark),'size bound');
 return {original_members:g,signed_joins:j,equivalence_transfers:eq,terminal:end.type};}

function scanAxes(K,raw,base,mask,first,last,source){
 let worker=solver(raw,K,base),P=worker.P,active33=new Set;for(let j=0;j<P[33].length;j++)for(let i=0;i<j;i++){let a=rep(sub(P[33][i],P[33][j]));if(!base.has(a))active33.add(a)}
 let tested=0,unactivated=0,prior33=0,held=0,bounded=[],proofs=[],positiveOnly=0;const eligible=new Uint8Array(N);for(let a=1;a<N;a++)if(worker.pairs[a].length)eligible[a]=1;
 function bad(a,s){let k=a*N+s;return !!(mask[k>>3]&(1<<(k&7)))||(base.has(a)&&base.get(a)!==s)}
 for(let d=first;d<=last;d++){if(d!==rep(d)||!d||base.has(d))continue;for(let s=0;s<N;s++){if(s===d||s===neg[d])continue;let a=rep(add(d,s)),b=rep(sub(d,s));if(d!==Math.min(d,a,b)||bad(d,s)||bad(a,s)||bad(b,s))continue;
 let h=d*N+s;if([246581,861356,1297*N+33].includes(h)){held++;continue}if([d,a,b].some(i=>active33.has(i))){prior33++;continue}
 if(!eligible[d]&&!eligible[a]&&!eligible[b]){unactivated++;continue}
 let q=worker.test(h);tested++;if(q.status==='proven contradiction'){q.audit=auditProof(q,raw,K,source);proofs.push(q)}else if(q.status==='bounded')bounded.push(h);else positiveOnly++;
 }}return {canonical_axis_range:[first,last],tested_singletons:tested,no_original_trigger:unactivated,examined_at_mark33:prior33,held_named_root:held,bounded_cases:bounded,unclassified_at_fixed_point:positiveOnly,new_families:proofs.length,proofs};
}
const [output,lo,hi]=process.argv.slice(2);if(!output||!/^\d+$/.test(lo)||!/^\d+$/.test(hi)||Number(lo)<1||Number(hi)>=2187||Number(lo)>Number(hi))throw Error('Usage: node global-class-census.mjs NEW_RESULT.json LOW_CANONICAL_AXIS HIGH_CANONICAL_AXIS');
const corpus=path.join(base,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native');
const frozen=read(path.join(corpus,'carrier-655-634/absolute-659652.json')),score=read(path.join(here,'mark-0033-thirty-two.json'));
const mask=inflateZlib(frozen.bitmask_zlib_base64,frozen.uncompressed_bytes);if(sha256(mask)!=='5d8e9678395eecd6acdf3387dc1c701a418f782a4e0edd005a9c97b769fae0cc')throw Error('wrong previous exclusions');
for(const q of score.certificates){const h=q.initial_case,d=Math.floor(h/N),s=h%N;for(let a of new Set([d,rep(add(d,s)),rep(sub(d,s))])){const j=a*N+s;mask[j>>3]|=1<<(j&7)}}
const verified=sha256(mask);if(verified!=='e5d6b21873ddaae19c8381c7003a0a5c424e466e0162e14771c304931dd5150c')throw Error('wrong current corpus');
const K=classMap(),raw=physical(),sample=load('sample');const result=scanAxes(K,raw,original(sample),mask,Number(lo),Number(hi),sample);result.input_sha256=verified;
fs.writeFileSync(output,JSON.stringify(result)+'\n',{flag:'wx'});
