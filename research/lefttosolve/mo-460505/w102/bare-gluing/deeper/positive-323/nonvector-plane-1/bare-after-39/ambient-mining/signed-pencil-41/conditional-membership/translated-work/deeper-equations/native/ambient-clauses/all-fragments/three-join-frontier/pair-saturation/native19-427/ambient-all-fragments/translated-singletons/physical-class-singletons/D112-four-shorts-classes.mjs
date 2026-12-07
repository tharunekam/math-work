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
function test(h,maxWrites=100000){const hs=Array.isArray(h)?h:[h],arms=new Set,D=new Map(base);for(const k of hs){const d=Math.floor(k/N),s=k%N;if(s===d||s===neg[d]||fam(d,s)!==k)throw Error('bad input family '+k);for(let a of [d,rep(add(d,s)),rep(sub(d,s))]){if(D.has(a)&&D.get(a)!==s)throw Error('signed table collision');D.set(a,s);arms.add(a)}}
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
 for(let k of [].concat(p.initial_case)){let d=Math.floor(k/q),s=k%q;for(let a of [d,axis(d,s),axis(d,negate(s))]){req(!D.has(a)||D.get(a)===s,'hypothesis');D.set(a,s)}}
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
function capReach(c,originalRows){
 const st=c.flags,lab=c.labels,pins=new Map,cites=new Map;let k=0;
 for(let row of originalRows.marks){let f=row.marked_plane,pts=new Set([row.component_start,...row.tree.map(e=>e[2])]);if(pts.size!==row.component_count)throw Error('old subtree size');
 for(let x of pts){let i=f*N+x;if(st[i]===1)throw Error('positive/capacity contradiction');pins.set(lab[i],i);k++;}}
 if(k!==888)throw Error('old capacity pins');
 for(let f=0;f<3481;f++){let inside=0;const mp=new Map;for(let x=0;x<N;x++){let i=f*N+x;if(st[i]===1)inside++;else if(!st[i]&&!pins.has(lab[i])){let r=lab[i];if(!mp.has(r))mp.set(r,[]);mp.get(r).push(x)}}for(let [r,pts] of mp)if(inside+pts.length>27&&!cites.has(r))cites.set(r,{mark:f,inside,representative:r,necessary_if_included:inside+pts.length,unknown_class_points:pts});}
 const extOld=[],extNew=[];for(let i=0;i<st.length;i++)if(!st[i]){let r=lab[i];if(pins.has(r)){extOld.push(i);st[i]=2}else if(cites.has(r)){extNew.push(i);st[i]=2}}
 return {added_by_original_888:extOld.length,additional_classes:cites.size,additional_exterior:extNew.length,original_capacity_class_representatives:[...pins],new_classes:[...cites.values()],original_capacity_copies:extOld,additional_capacity_indices:extNew,final_flags_sha256:sha256(st)};}
function independentSignedFixed(raw,K,b,proot,pred){
const U=2187,count=K.length,table=new Map(b),coords=new Map(proot.positive_by_mark);
for(let key of [].concat(proot.initial_case)){let d=Math.floor(key/U),s=key%U;for(let a of [d,rep(add(d,s)),rep(sub(d,s))])table.set(a,s)}
const graph=new Map,seenEdge=new Set;let rawAttempts=0;
for(let f=3480;f>=0;f--){let ps=new Set(coords.get(f)||[]);for(let x=U-1;x>=0;x--)if(raw[f*U+x]===1)ps.add(x);
 for(let x of ps)for(let [a,s] of table)for(let dx of [neg[a],a]){const y=add(x,dx),z=sub(s,add(x,y)),c=K[f*U+y],d=K[f*U+z];rawAttempts++;if(c===d)continue;let small=Math.min(c,d),large=Math.max(c,d),id=small*count+large;if(seenEdge.has(id))continue;seenEdge.add(id);if(!graph.has(c))graph.set(c,[]);if(!graph.has(d))graph.set(d,[]);graph.get(c).push(d);graph.get(d).push(c);}}
const connected=new Map;let comps=0;for(let start of graph.keys()){if(connected.has(start))continue;comps++;let arr=[start],j=0,repr=start;connected.set(start,start);while(j<arr.length){const a=arr[j++];if(a<repr)repr=a;for(let n of graph.get(a))if(!connected.has(n)){connected.set(n,start);arr.push(n)}}for(let n of arr)connected.set(n,repr)}
let final=new Uint32Array(count),color=new Uint8Array(count);for(let i=count-1;i>=0;i--){let r=connected.get(K[i])??K[i];final[i]=r;if(raw[i]){if(color[r]&&color[r]!==raw[i])throw Error('polarity contradiction');color[r]=raw[i]}}
for(let [f,ps] of coords)for(let x of ps){let r=final[f*U+x];if(color[r]===2)throw Error('root contradiction');color[r]=1}
let output=new Uint8Array(count);for(let i=0;i<count;i++)output[i]=color[final[i]];let hashes=[sha256(new Uint8Array(final.buffer)),sha256(output)];if(hashes[0]!==pred.classmap_sha256||hashes[1]!==pred.physical_flags_sha256)throw Error('independent class/flag replay failed');return {checked_root:proot.initial_case,edges_visited:rawAttempts,distinct_nontrivial_class_edges:seenEdge.size,nontrivial_components:comps,incident_original_classes:graph.size,matched_labels_sha256:hashes[0],matched_physical_sha256:hashes[1]};}
const [output]=process.argv.slice(2);if(!output)throw Error('Usage: node D112-four-shorts-classes.mjs NEW_RECEIPT.json');
const K=classMap(),raw=physical(),b=original(load('sample')),w=solver(raw,K,b),root=[246581,1651185,1701486,1987983,2114829],positive=w.test(root);if(positive.status!=='positive fixed point')throw Error('unexpected positive frontier');const r=rootedFlags(K,raw,b,root,positive),reverse=independentSignedFixed(raw,K,b,positive,r.stats),capacity=capReach(r,read(path.resolve(here,'../../plane-capacity.json')));delete r.flags;delete r.labels;
fs.writeFileSync(output,JSON.stringify({positive,closure:r,independent:reverse,capacity})+'\n',{flag:'wx'});
