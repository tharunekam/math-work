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

function rootedFlags(K,flags,base,h,pos){
const F=3481,live=K.slice(),N=2187,plus=new Map(pos.positive_by_mark),D=new Map(base);for(let k of [].concat(h)){let d=Math.floor(k/N),s=k%N;for(let a of [d,rep(add(d,s)),rep(sub(d,s))]){if(D.has(a)&&D.get(a)!==s)throw Error('root sign conflicts');D.set(a,s)}}
const orig=Array.from({length:F},()=>[]);for(let i=0;i<flags.length;i++)if(flags[i]===1)orig[Math.floor(i/N)].push(i%N);
function root(i){while(live[i]!==i){live[i]=live[live[i]];i=live[i]}return i}
let merged=0,attempts=0;for(let f=0;f<F;f++){let p=[...orig[f],...(plus.get(f)||[])];for(let x of p)for(let [d,s] of D)for(let dx of [d,neg[d]]){let y=add(x,dx),z=sub(s,add(x,y));if(y===z||z===x)throw Error('collapsed or degenerate signed line');let a=root(f*N+y),b=root(f*N+z);attempts++;if(a!==b){live[Math.max(a,b)]=Math.min(a,b);merged++}}}
const state=new Uint8Array(flags.length);for(let i=0;i<flags.length;i++){live[i]=root(i);if(flags[i]){const r=live[i];if(state[r]&&state[r]!==flags[i])throw Error('mixed physical class');state[r]=flags[i]}}
for(let [f,pts] of plus)for(let x of pts){let a=live[f*N+x];if(state[a]===2)throw Error('positive reaches exterior');state[a]=1}
let out=new Uint8Array(flags.length),positive=0,exterior=0,pd=[],ex=[];for(let i=0;i<out.length;i++){out[i]=state[live[i]];if(out[i]===1){positive++;if(!flags[i])pd.push(i)}else if(out[i]===2){exterior++;if(!flags[i])ex.push(i)}}
if(pd.length!==pos.new_positive_cells)throw Error('did not reach positive fixed point');return {stats:{root_family:h,extra_link_attempts:attempts,additional_class_unions:merged,extra_positive:pd.length,extra_exterior:ex.length,positive,exterior,classmap_sha256:sha256(new Uint8Array(live.buffer)),physical_flags_sha256:sha256(out)},positive_indices:pd,exterior_indices:ex,flags:out,labels:live};}
function triangleConsequences(raw,mask,D){
const F=raw.length/N,P=Array.from({length:F},()=>[]);for(let i=0;i<raw.length;i++)if(raw[i]===1)P[Math.floor(i/N)].push(i%N);
let n=P.reduce((s,q)=>s+q.length*(q.length-1)*(q.length-2)/2,0),head=new Int32Array(N*N).fill(-1),next=new Int32Array(n),fr=new Uint16Array(n),anchor=new Uint16Array(n),loc=0;
const code=(x,y,z)=>{let a=sub(y,x),b=sub(z,x);return Math.min(a,b)*N+Math.max(a,b)};
for(let f=0;f<F;f++){let p=P[f];for(let x of p)for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)if(x!==p[i]&&x!==p[j]){let key=code(x,p[i],p[j]);next[loc]=head[key];fr[loc]=f;anchor[loc]=x;head[key]=loc++}}if(loc!==n)throw Error('triangle count');
let seen=new Set,force=new Map,equalities=[],conflicts=[],stats={native_lines:0,unassigned_triples:0,proven_distinct_unassigned_triples:0,all_checks:0};
for(let f=0;f<F;f++){let p=P[f];for(let x of p)for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)if(x!==p[i]&&x!==p[j]){const id=code(x,p[i],p[j]);for(let a=head[id];a!==-1;a=next[a]){
 let g=fr[a],d=sub(x,anchor[a]);if(g>f||(f===g&&(!d||d>neg[d])))continue;let k=(f*F+g)*N+d;if(seen.has(k))continue;seen.add(k);stats.all_checks++;
 let C=p.filter(y=>raw[g*N+sub(y,d)]===1);if(C.length<3)throw Error('misindexed contact');let [l,m,o]=C,t=add(l,add(m,o)),ax=[rep(sub(l,m)),rep(sub(l,o)),rep(sub(m,o))],expected=fam(ax[0],t);let reason=null;
 if(C.length>=4)reason=['four',C.slice(0,4)];else{let b=ax.find(y=>D.has(y)&&D.get(y)!==t);if(b!==undefined)reason=['prescribed',b,D.get(b)];else{let z=ax.find(y=>{let j=y*N+t;return (mask[j>>3]>>(j&7))&1});if(z!==undefined)reason=['forbidden-sum',z,t];}}
 if(!reason&&ax.some(y=>D.get(y)===t)){stats.native_lines++;continue;}
 let clash=null;for(let y of p){let z=sub(y,d);if(raw[g*N+z]===2){clash=[y,z,1,2];break}}if(!clash)for(let z of P[g]){let y=add(z,d);if(raw[f*N+y]===2){clash=[y,z,2,1];break}}
 let union=p.length+P[g].length-C.length,stub={f,g,shift:d,common:C.slice(0,reason?.[0]==='four'?4:3)};
 if(reason){let pnew=0,enew=0;for(let l=0;l<N;l++){let x=raw[f*N+l],y=raw[g*N+sub(l,d)];if(!x&&y===1||!y&&x===1)pnew++;else if(!x&&y===2||!y&&x===2)enew++}let event={...stub,reason,positive_transfers:pnew,exterior_transfers:enew};equalities.push(event);if(clash||union>27)conflicts.push({...event,clash,union});continue;}
 stats.unassigned_triples++;if(!clash&&union<=27)continue;stats.proven_distinct_unassigned_triples++;if(!force.has(expected))force.set(expected,{family:expected,arms:ax,total:t,...stub,distinction:clash||['overfull',union]});
}}}
return {anchored_triangles:n,stats,new_positive_signed_families:[...force.values()],equalities,conflicts};
}
function progress(root0,firstFlags,absolute,Ds,initialTriangles,maxWaves){
 let L=root0.labels,f=firstFlags.slice(),states=[],seen=new Set;function find(x){while(x!==L[x]){L[x]=L[L[x]];x=L[x]}return x}
 function merge(x,y){let a=find(x),b=find(y);if(a===b)return 0;L[Math.max(a,b)]=Math.min(a,b);return 1}
 for(let r=0;r<maxWaves;r++){
 let t=r?triangleConsequences(f,absolute,Ds):initialTriangles,combined=0,newIdentities=[],newSigns=[],signedUnions=0;
 if(t.conflicts.length)return {states,outcome:'three-point contradiction',certificate:t.conflicts[0]};
 for(let w of t.new_positive_signed_families){let k=w.family,d=Math.floor(k/N),s=k%N;for(let a of new Set([d,rep(add(d,s)),rep(sub(d,s))])){if(Ds.has(a)&&Ds.get(a)!==s)return {states,outcome:'incompatible forced sign',certificate:w};if(!Ds.has(a))Ds.set(a,s)}newSigns.push(w)}
 for(let eq of t.equalities){let key=[eq.f,eq.g,eq.shift].join();if(seen.has(key))continue;seen.add(key);let n=0;for(let x=0;x<N;x++)n+=merge(eq.f*N+x,eq.g*N+sub(x,eq.shift));if(n){newIdentities.push({...eq,new_class_unions:n});combined+=n}}
 for(let i=0;i<f.length;i++)if(f[i]===1){let mark=Math.floor(i/N),x=i%N;for(let [d,s] of Ds)for(let delta of [d,neg[d]]){let y=add(x,delta),z=sub(s,add(x,y));signedUnions+=merge(mark*N+y,mark*N+z)}}
 let colors=new Uint8Array(f.length),where=new Uint32Array(f.length);for(let i=0;i<f.length;i++){L[i]=find(i);let k=L[i];if(f[i]){if(colors[k]&&colors[k]!==f[i])return {states,outcome:'opposite class polarities',wave:r+1,certificate:{oldA:where[k],oldB:i,representative:k,newIdentities,newSigns}};colors[k]=f[i];where[k]=i}}
 let newPositive=[],newExterior=[],F=new Uint8Array(f.length);for(let i=0;i<F.length;i++){F[i]=colors[L[i]];if(!f[i]&&F[i]===1)newPositive.push(i);if(!f[i]&&F[i]===2)newExterior.push(i)}
 let forceOutside=new Map;for(let m=0;m<3481;m++){let p=0,ct=new Map;for(let x=0;x<N;x++){let i=m*N+x;if(F[i]===1)p++;else if(!F[i])ct.set(L[i],(ct.get(L[i])||0)+1)}if(p>27)return {states,outcome:'28-positive in merged class',wave:r+1,certificate:{mark:m,newIdentities,newSigns}};for(let [k,v] of ct)if(p+v>27&&!forceOutside.has(k))forceOutside.set(k,{mark:m,inside:p,unknown:v})}
 const cap=[];for(let i=0;i<F.length;i++)if(!F[i]&&forceOutside.has(L[i])){F[i]=2;cap.push(i)}
 states.push({wave:r+1,initial_sha256:sha256(f),triangle_contacts:t.stats.all_checks,triangle_equalities:t.equalities.length,new_plane_identities:newIdentities,new_signed_choices:newSigns,new_signed_class_unions:signedUnions,new_plane_class_unions:combined,new_positive:newPositive,new_exterior:newExterior,capacity_classes:[...forceOutside],capacity_added:cap,final_class_sha256:sha256(new Uint8Array(L.buffer)),final_physical_sha256:sha256(F)});f=F;if(!newPositive.length&&!newExterior.length&&!cap.length&&!newSigns.length)return {states,outcome:'full signed-class, identity and 27-capacity fixed point',flags:f};}
 return {states,outcome:'bounded with verified progress',flags:f};
}
const [output]=process.argv.slice(2);if(!output)throw Error('Usage: node D112-translated-fixed-point.mjs NEW_RECEIPT.json');
const frozen=read(path.join(here,'D112-four-shorts-polarities.json')),r=read(path.join(here,'D112-871246.json'));
const raw=physical(),K=classMap(),b=original(load('sample')),h=frozen.conditional_root,st=rootedFlags(K,raw,b,h,frozen.positive);if(st.stats.physical_flags_sha256!==frozen.closure.stats.physical_flags_sha256)throw Error('initial root reconstruction');
for(let a of [frozen.capacity.original_capacity_copies,frozen.capacity.additional_capacity_indices])for(let i of a){if(st.flags[i])throw Error('bad capacity pin');st.flags[i]=2}if(sha256(st.flags)!==frozen.capacity.final_flags_sha256)throw Error('capacity physics');
for(let k of h){let d=Math.floor(k/N),s=k%N;for(let a of [d,rep(add(d,s)),rep(sub(d,s))])b.set(a,s)}
const mask=inflateZlib(r.bitmask_zlib_base64,r.uncompressed_bytes);if(sha256(mask)!==r.bitmask_sha256)throw Error('rooted signed mask');
const triangles=triangleConsequences(st.flags,mask,b),fixed=progress(st,st.flags,mask,b,triangles,6);delete fixed.flags;
fs.writeFileSync(output,JSON.stringify({triangles,fixed})+'\n',{flag:'wx'});