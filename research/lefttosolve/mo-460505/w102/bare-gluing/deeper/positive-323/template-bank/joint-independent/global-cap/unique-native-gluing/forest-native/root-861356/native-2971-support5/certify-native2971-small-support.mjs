// W102 specimen 323. Replay one fixed support-7/support-5 case in Node >= 22.
// node native2971-case.mjs <native5-id> <output.json> [support:id ...]
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { inflateSync } from 'node:zlib';
import { writeFileSync, readFileSync, existsSync, mkdirSync } from 'node:fs';
const sources={
  "roster": [
    "29404cd6ed5e1e34980068ddb9c6af26f12ac82e",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"
  ],
  "classes": [
    "d6251ffecd94f019b9adf77e07b5fc4aeaef88a6",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/manifest.json"
  ],
  "class2971": [
    "d823d5a47b1f1e3f735c34f918603eb743a1e04b",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/conditional-class-map.json"
  ],
  "necessary": [
    "46d809f3ddd3a07330ea6e138711d29c31bbd12c",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/initial-59.json"
  ],
  "basic": [
    "7272c26ac53a3fa2292af0d3f61f936e0d69c371",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/anchored-conflicts.json"
  ],
  "c2971": [
    "f0207a87b25c98a610bac85dd8e17b899dbd2c02",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/global-membership-2971.json"
  ],
  "translated": [
    "0ea88abbb9c5a53086a1ffadeb55b82f4056dbca",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/translated-2971-physical.json"
  ],
  "physical": [
    "01d1f493d9882b9ca3c7c60100b9dc0c7ed705d4",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-full-pair-exterior.json"
  ],
  "latest": [
    "45e06efcb1b0071555410dacc85189a5444df106",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-665319.json"
  ],
  "prior": [
    "6cf5752783d49f3250f61653cef16f02206ec5e9",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/three-host-30401.json"
  ],
  "cap": [
    "25abd8ada7675dfb2a5eaaa7f30c52e95ba5efca",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-domain-7751.json"
  ],
  "classComp": [
    "4e2bc89db67b5c7ddc8e13b072d5921ff6416b3d",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/class-aware-11953.json"
  ],
  "more": [
    "89fcf4de162603ec0337523d5cdfe5c6fb772f10",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/short1187-and-translates-3455.json"
  ],
  "last": [
    "6526f11636a7498a7a094dff8efbda53948b4df8",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/after-d33-two-donors-2516.json"
  ],
  "oldAdj": [
    "5810cab482ab8fd3f187c5dd9b5986b4500c9344",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/three-donor-old-binaries.json"
  ],
  "horn": [
    "550ff54654db96f02b74516b899959bb5af7ab8b",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json"
  ],
  "f0": [
    "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json"
  ],
  "f1": [
    "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-1150.json"
  ],
  "f2": [
    "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-2300.json"
  ],
  "f3": [
    "fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-3450.json"
  ]
};
function pinned(ref,path){
 const cache=process.env.W102_PIN_CACHE;
 const filename=cache && cache+'/'+ref+'-'+path.split('/').at(-1);
 if(filename && existsSync(filename))return JSON.parse(readFileSync(filename,'utf8'));
 return JSON.parse(execFileSync('git',['show',ref+':'+path],{maxBuffer:16*1024*1024}));
}
function hash(u){return createHash('sha256').update(u).digest('hex');}
function inflate(s,n){
 const b=inflateSync(Buffer.from(s,'base64'));
 if(b.length!==n)throw Error('expected '+n+' decompressed bytes, got '+b.length);
 return Uint8Array.from(b);
}
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=(s)=>Uint8Array.from(Buffer.from(s,'base64'));
function assemble(records,inflate,sha){
 const N=2187,L=3481*N,pack=records.roster,b=inflate(pack.grouped_zlib_base64,pack.grouped_bytes),view=new DataView(b.buffer,b.byteOffset,b.byteLength),negative=new Uint16Array(N);
 for(let i=1;i<N;i++)negative[i]=(3-i%3)%3+3*negative[Math.floor(i/3)];let i=0;const byte=()=>b[i++],word=()=>{let n=view.getUint16(i,true);i+=2;return n;},long=()=>{let n=view.getUint32(i,true);i+=4;return n;},groups=[];
 for(let s=0;s<36;s++){if(byte()!==s)throw Error('support mismatch');const gs=word(),g=[];for(let h=0;h<gs;h++){let axes=Array.from({length:13},word),rows=word();for(let r=0;r<rows;r++){let id=word(),totals=[0,...Array.from({length:3},()=>{let tag=byte(),a=axes[tag&15];return tag&16?negative[a]:a;})],codes=long(),signs=axes.map((d,k)=>[d,totals[(codes>>>(2*k))&3]]);let cells=totals.slice(1).map(t=>N*Math.min(...signs.filter(x=>x[1]===t).map(x=>x[0]))+t).concat(signs.filter(x=>!x[1]).map(x=>N*x[0]));g.push({s,id,signs,cells});}}groups.push(g);}if(i!==b.length)throw Error('native file length');
 function integers(u){let a=[],d=0,m=1;for(let c of u){d+=(c&127)*m;if(c<128){a.push(d);d=0;m=1;}else m*=128;}if(m!==1)throw Error('truncated integer');return a;}
 const K=new Uint32Array(L);for(let j=0;j<L;j++)K[j]=j;
 for(let sh of records.classShards){let u=inflate(sh.zlib_base64,sh.uncompressed_bytes);if(sha(u)!==sh.uncompressed_sha256)throw Error('bare class part');let a=integers(u),i=0,old=0;while(i<a.length){old+=a[i++];let c=a[i++],src=old;while(c--){src+=a[i++];if(K[src]!==src||src<=old)throw Error('class overlap');K[src]=old;}}}
 if(sha(new Uint8Array(K.buffer))!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')throw Error('bare class map');
 const modifications=new Map;for(let s of records.specificShards){let u=inflate(s.zlib_base64,s.raw_bytes);if(sha(u)!==s.raw_sha256)throw Error('conditional class part');let a=integers(u),src=0;for(let i=0;i<a.length;i+=2){src+=a[i];let dst=src-a[i+1];if(K[src]!==src||K[dst]!==dst||dst>=src||modifications.has(src))throw Error('bad replacement');modifications.set(src,dst);}}
 for(let i=0;i<L;i++)if(modifications.has(K[i]))K[i]=modifications.get(K[i]);if(sha(new Uint8Array(K.buffer))!==records.class2971.raw_canonical_u32_label_sha256)throw Error('conditional class map');
 const F=new Uint8Array(L);for(let j=0;j<4;j++){let f=records['f'+j];F.set(inflate(f.flags_zlib_base64,N*f.planes),N*f.plane_start);}
 if(sha(F)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('bare physical flags');
 function overlay(rec,status){let u=inflate(rec.zlib_base64,rec.uncompressed_bytes??rec.bytes);if(sha(u)!==(rec.raw_sha256??rec.sha256))throw Error('bad physical overlay');let ix=0;for(let d of integers(u)){ix+=d;if(ix>=L||F[ix])throw Error('invalid overlay coordinate');F[ix]=status;}}
 for(let s of [records.c2971,records.translated]){overlay(s.new_interior,1);overlay(s.new_exterior,2);}
 for(let i of records.necessary.additional_exterior_physical_indices)F[i]=2;if(sha(F)!==records.class2971.conditional_flag_sha256)throw Error('final geometry');
 let R=new Map([[1,0]]);for(let g of groups){let common=g[0].cells.find(k=>g.every(r=>r.cells.includes(k)));if(!common)throw Error('missing native sign');for(let [d,t]of g[0].signs)if(t===common%N)R.set(d,t);}if(R.size!==109)throw Error('original table');for(let e of groups[7].find(r=>r.id===2971).signs)R.set(...e);R.set(1187,0);
 return {K,F,R,groups,negative};
}

function coordinateTables(){
 const N=2187,add=new Uint16Array(N*N),neg=new Uint16Array(N);for(let x=0;x<N;x++){neg[x]=(3-x%3)%3+3*neg[Math.floor(x/3)];for(let y=0;y<N;y++)add[x*N+y]=(x+y)%3+3*add[Math.floor(x/3)*N+Math.floor(y/3)];}
 const plus=(x,y)=>add[x*N+y],minus=(x,y)=>plus(x,neg[y]),projective=x=>Math.min(x,neg[x]),key=(x,y,z)=>N*Math.min(projective(minus(x,y)),projective(minus(y,z)),projective(minus(z,x)))+plus(x,plus(y,z));
 return {add,neg,plus,minus,projective,key};
}

function signedModelClosure(ctx,K,F,positive,laws,equalities){
 const N=2187,L=K.length,parent=K.slice(),truth=new Uint8Array(L),last=new Uint8Array(L);let conflict=null;
 for(let i=0;i<L;i++){if(F[i]&&truth[K[i]]&&truth[K[i]]!==F[i])throw Error('bad input');if(F[i])truth[K[i]]=F[i];}
 function root(i){while(parent[i]!==i)i=parent[i]=parent[parent[i]];return i;}
 function link(x,y,e){let a=root(x),b=root(y);if(a===b)return;if(truth[a]&&truth[b]&&truth[a]!==truth[b]){conflict=[x,y,e];return;}if(a>b)[a,b]=[b,a];parent[b]=a;truth[a]=truth[a]||truth[b];}
 for(let [f,g,s]of equalities){for(let y=0;y<N;y++){link(N*f+ctx.plus(s,y),N*g+y,['translation',f,g,s]);if(conflict)return{conflict};}}
 const signed=[...laws].flatMap(([d,t])=>[[d,t],[ctx.neg[d],t]]);
 const counts=[];let more;do{more=0;for(let i=0;i<L;i++){if(last[i]||truth[root(i)]!==1)continue;last[i]=1;more++;let x=i%N,off=i-x;for(let [d,t]of signed){let y=ctx.plus(x,d),z=ctx.minus(t,ctx.plus(x,y));link(off+y,off+z,i);if(conflict)return{conflict};}}counts.push(more);}while(more);
 const flags=new Uint8Array(L);for(let i=0;i<L;i++){parent[i]=root(i);flags[i]=truth[parent[i]];}return{flags,labels:parent,counts};
}

function normalizeTriples(ctx,F,old,signs,blocked){
 const {plus,minus,projective,key}=ctx,N=2187,nf=3481,byKey=new Map,probes=[];
 const pos=Array.from({length:nf},(_,f)=>{let p=[];for(let i=0;i<N;i++)if(F[f*N+i]===1)p.push(i);return p;});
 for(let f=0;f<nf;f++){let p=pos[f],o=f*N;for(let i=2;i<p.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  let x=p[k],y=p[j],z=p[i],t=plus(x,plus(y,z));if(signs.get(projective(minus(x,y)))===t)continue;
  let offsets=[[x,y,z],[y,z,x],[z,x,y]].map(([a,b,c])=>{let u=minus(b,a),v=minus(c,a);return[N*Math.min(u,v)+Math.max(u,v),a];});
  let canonical=Math.min(...offsets.map(a=>a[0]));let hits=byKey.get(canonical);if(!hits){hits=[];byKey.set(canonical,hits);}for(let [k,anchor]of offsets)if(k===canonical){hits.push(o+anchor);if(old[o+x]!==1||old[o+y]!==1||old[o+z]!==1)probes.push([canonical,o+anchor]);}
 }}
 const seen=new Set,equalities=[],forced=[];for(let [k,p]of probes){for(let q of byKey.get(k)){if(p===q)continue;let f=Math.floor(p/N),g=Math.floor(q/N),s=minus(p%N,q%N);if(f>g||f===g&&s>ctx.neg[s]){[f,g]=[g,f];s=ctx.neg[s];}let a=(f*nf+g)*N+s;if(seen.has(a))continue;seen.add(a);let common=pos[g].map(y=>plus(s,y)).filter(x=>F[N*f+x]===1);
 if(common.length<3)throw Error('misaligned three points');let [x,y,z]=common,d=key(x,y,z),t=d%N,axis=[projective(minus(x,y)),projective(minus(y,z)),projective(minus(z,x))],fixed=axis.find(b=>signs.has(b)&&signs.get(b)!==t);
 let why=common.length>=4?['four']:fixed!==undefined?['fixed',fixed,signs.get(fixed)]:blocked(d)?['forbidden',d]:null;
 let target=pos[f].find(x=>F[N*g+minus(x,s)]===2),opposing=target===undefined?null:[f,target,g,minus(target,s)];if(!opposing){target=pos[g].find(x=>F[N*f+plus(x,s)]===2);if(target!==undefined)opposing=[g,target,f,plus(target,s)];}
 const record=[f,g,s,common.slice(0,4),why,opposing];if(why&&opposing)return{equalities,forced,terminal:record};if(why)equalities.push(record);else if(opposing)forced.push([d,record]);
 }}return{equalities,forced,terminal:null};
}

function branchMask(ctx,records,inf,base){
 const {projective,plus,minus}=ctx,N=2187;const bits=inf(records.latest.bitmask_zlib_base64,records.latest.uncompressed_bytes),raw=inf(records.physical.bitmask_zlib_base64,records.physical.uncompressed_bytes);for(let i=0;i<bits.length;i++)bits[i]|=raw[i];
 function mark(k){let t=k%N,d=(k-t)/N;for(let v of [d,projective(plus(d,t)),projective(minus(d,t))]){let x=N*v+t;bits[x>>>3]|=1<<(x%8);}}
 function del(data){let a=[],t=0,d=0,m=1;for(let c of Uint8Array.fromBase64(data)){t+=(c&127)*m;if(c<128){a.push(d+=t);m=1;t=0;}else m*=128;}return a;}
 function rows(j,key,len){let b=inf(j[key],len),s=[];for(let i=0;i<b.length;i+=8192)s.push(String.fromCharCode(...b.subarray(i,i+8192)));return JSON.parse(s.join(''));}
 for(let k of del(records.prior.key_differences_b64))mark(k);for(let k of del(records.cap.key_differences_base64))mark(k);for(let k of del(records.classComp.canonical_LEB128_deltas_base64))mark(k);
 for(let r of rows(records.more,'packed_json_zlib_base64',records.more.wire_length))mark(r[0]);for(let r of rows(records.last,'witness_json_zlib_base64',records.last.uncompressed_bytes))mark(r[0]);
 let prior=new Set,live=new Set;
 const g=base.groups,roster=Uint8Array.fromBase64(records.cap.native_domains[2].raw_native_36x8192_LSB_base64);
 for(let support of g){for(let row of support){let k=row.s*8192+row.id;for(let c of row.cells){if(c%N){prior.add(c);if(roster[k>>>3]&(1<<(k%8)))live.add(c);}}}}
 for(let k of prior)if(!live.has(k))mark(k);
 for(let c of g[7].find(r=>r.id===2971).cells)for(let k of records.oldAdj.positive_donor_neighbors[c]||[])mark(k);
 let repeat;do{repeat=false;for(let [a,targets]of records.horn.edges){if(!(bits[a>>>3]&(1<<(a%8)))&&targets.some(k=>bits[k>>>3]&(1<<(k%8)))){mark(a);repeat=true;}}}while(repeat);
 return bits;
}

function runCase(ctx,base,id,other,abstractMask,maxStages=6,returnLedger=false){
 const N=2187,L=base.F.length,R=new Map(base.R),selected=[[7,2971],[5,id],...other],hist=[],otherRows=[];
 for(let [s,i]of selected.slice(1)){let row=base.groups[s].find(r=>r.id===i);if(!row)throw Error('missing registered ID');for(let [d,t]of row.signs){if(R.has(d)&&R.get(d)!==t)return{selected,verdict:'inconsistent signed native tables',terminal:[d,t,R.get(d)],hist};R.set(d,t);}otherRows.push(row);}
 const seen=new Set,blocked=k=>!!(abstractMask[k>>>3]&(1<<(k%8)));let K=base.K,F=base.F,comparison=F,eq=[],newOut=[];
 for(let wave=0;wave<maxStages;wave++){
  if(newOut.length){F=F.slice();for(let i of newOut){if(F[i]===1)return{selected,verdict:'capacity conflicts with interior',terminal:i,hist};F[i]=2;}}
  const res=signedModelClosure(ctx,K,F,null,R,eq);if(res.conflict)return{selected,verdict:'signed membership clash',terminal:res.conflict,hist};
  const V=res.flags,J=res.labels;let inCount=0,outCount=0;const capacity=new Map;
  for(let f=0;f<3481;f++){let p=[],unknown=new Map;for(let x=0;x<N;x++){let i=N*f+x;if(V[i]===1){p.push(x);inCount++;}else if(V[i]===2)outCount++;else unknown.set(J[i],1+(unknown.get(J[i])||0));}if(p.length>27)return{selected,verdict:'28-point plane',terminal:[f,p.slice(0,28)],hist};for(let [k,c]of unknown)if(p.length+c>27&&!capacity.has(k))capacity.set(k,[f,p.length,c]);}
  const v=normalizeTriples(ctx,V,comparison,R,blocked);if(v.terminal)return{selected,verdict:'opposite incidences in equal translated planes',terminal:v.terminal,hist};
  let fresh=[];for(let row of v.equalities){let [f,g,s]=row,key=(f*3481+g)*N+s;if(!seen.has(key)){fresh.push(row);seen.add(key);}}
  let signs=[];for(let [k,proof]of v.forced){let t=k%N,d=(k-t)/N,axes=[d,ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t))];for(let a of axes){if(R.has(a)&&R.get(a)!==t)return{selected,verdict:'a common line has incompatible signed arms',terminal:{k,proof,disagreement:[a,R.get(a)],signed_this_round:signs},hist};}if(axes.some(a=>!R.has(a))){for(let a of axes)R.set(a,t);signs.push([k,proof]);}}
  let ext=[];if(capacity.size){for(let i=0;i<L;i++)if(!V[i]&&capacity.has(J[i]))ext.push(i);}
  hist.push({inCount,outCount,scans:res.counts,planes:fresh,signs,capacity:[...capacity],newExteriors:ext.length});if(!fresh.length&&!signs.length&&!ext.length){let result={selected,verdict:'bounded fixed point',hist};if(returnLedger)result.ledger={K:J,F:V,R,groups:base.groups};return result;}
  comparison=F;K=J;F=V;eq=fresh;newOut=ext;
 }
 return{selected,verdict:'stage limit',hist};
}
function minimalWitness(ctx,base,row,terminal,denied,positive,next){
 const N=2187,{F,K}=base,R=new Map(base.R);for(const s of row.signs)R.set(...s);
 const added=row.signs.filter(([d])=>!base.R.has(d)),known=new Map,queue=[];let clash;
 const value=q=>F[q]||known.get(q)?.status||0;
 function force(a,b,e){const u=value(a),v=value(b);if(!u||v===u||clash)return;if(v){clash=[a,b,e];return;}known.set(b,{status:u,from:a,edge:e});if(u===1)for(let i=b;i>=0;i=next[i]-1)queue.push(i);}
 function anchor(i,laws){const x=i%N,off=i-x;for(const [d,t] of laws)for(const v of [d,ctx.neg[d]]){const y=ctx.plus(x,v),z=ctx.minus(t,ctx.plus(x,y)),a=K[off+y],b=K[off+z];if(a===b)continue;const u=value(a),w=value(b);if(u&&u!==w)force(a,b,[i,y,z]);else if(w&&!u)force(b,a,[i,y,z]);if(clash)return;}}
 let count;do{count=known.size;for(const i of positive){anchor(i,added);if(clash)break;}for(let n=0;n<queue.length&&!clash;n++)anchor(queue[n],R);}while(!clash&&count!==known.size);
 let inputs=new Map,trace=[],done=new Set;
 function prove(k){if(done.has(k))return;if(F[k]){inputs.set(k,F[k]);done.add(k);return;}let r=known.get(k);if(!r)throw Error('missing endpoint '+row.id+'/'+k);
 prove(K[r.edge[0]]);prove(r.from);trace.push([...r.edge,r.from,k,r.status]);done.add(k);}
 let outcome;
 if(clash){let [a,b,e]=clash;prove(K[e[0]]);prove(a);prove(b);outcome=['line',a,b,e];}
 else if(terminal?.length===6){let [f,g,s,common,why,apart]=terminal;
 for(let x of common){let y=ctx.minus(x,s);if(value(K[N*f+x])!==1||value(K[N*g+y])!==1)throw Error('unproved common point');prove(K[N*f+x]);prove(K[N*g+y]);}
 const [f1,x,f2,y]=apart;if(value(K[N*f1+x])!==1||value(K[N*f2+y])!==2)throw Error('unproved separation');prove(K[N*f1+x]);prove(K[N*f2+y]);
 if(!((f1===f&&f2===g&&ctx.minus(x,s)===y)||(f1===g&&f2===f&&ctx.plus(x,s)===y)))throw Error('separating coordinates');
 if(common.length===3){let [x,y,z]=common,k=ctx.key(x,y,z),t=k%N;
 if(!(denied[k>>>3]&(1<<(k%8)))&&![[x,y],[y,z],[z,x]].some(([a,b])=>{let d=ctx.projective(ctx.minus(a,b));return R.has(d)&&R.get(d)!==t;}))throw Error('unproved noncollinear triangle');}
 outcome=['planes',...terminal];
 }else throw Error('no reconstructed contradiction '+row.id);
 return{id:row.id,base_facts:[...inputs].sort((a,b)=>a[0]-b[0]),trace,terminal:outcome};
}
const records=Object.fromEntries(Object.entries(sources).map(([k,[pin,p]])=>[k,pinned(pin,p)]));
records.classShards=records.classes.shards.map(s=>pinned(s.commit,"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/"+s.file));
records.specificShards=records.class2971.parts.map(s=>pinned(s.commit,s.file));
const base=assemble(records,inflate,hash),ctx=coordinateTables();
const denied=branchMask(ctx,records,inflate,base);



const id=Number(process.argv[2]),projectionFile=process.argv[3],childDir=process.argv[4],out=process.argv[5];
if(!id||!out)throw Error('expected native5-id projection-file child-directory result-file');
const parent=runCase(ctx,base,id,[],denied,8,true),ledger=parent.ledger,projection=JSON.parse(readFileSync(projectionFile,'utf8'));
if(!ledger||!records.necessary.native_ids[5].includes(id))throw Error('invalid parent');
const m=projection.order[0][0],allowed=new Set(records.necessary.native_ids[m]),children=projection.ids[m],other=projection.removed.filter(r=>r[0]===m);
const combined=[...children,...other.map(r=>r[1])].sort((a,b)=>a-b);
if(JSON.stringify(combined)!==JSON.stringify([...allowed].sort((a,b)=>a-b)))throw Error('incomplete compulsory mark');
const index=new Map(ledger.groups[m].map(r=>[r.id,r])),needs=new Map(),witnesses=new Map(),final=[];
for(const [,i,why] of other){
 const row=index.get(i);
 if(why[0]==='inside-inside-exterior or prior signed exclusion'){
   const k=why[1];if(!row.cells.includes(k))throw Error('cell not assigned');
   if(denied[k>>>3]&(1<<(k%8))){final.push([i,'pinned negative',k]);continue;}
   if(!needs.has(k)){
    needs.set(k,1);const t=k%2187,d=Math.floor(k/2187);
    for(const a of new Set([d,ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t))])){let v=witnesses.get(a);if(!v)witnesses.set(a,v=[]);v.push([k,t]);}
   }final.push([i,'signed line',k]);
 }else if(why[0]==='forbidden projective intersection'){
   const [,s,j]=why,opt=ledger.groups[s].find(a=>a.id===j);if(!parent.selected.some(([q,r])=>q===s&&r===j))throw Error('not a fixed mark');
   const overlap=row.signs.flatMap(([a,t])=>opt.signs.filter(([b])=>a===b).map(([,u])=>[a,t,u]));if(overlap.length===13&&overlap.every(([,a,b])=>a===b))throw Error('same model is compatible');if(overlap.length<2&&!overlap.some(([,u,t])=>u||t))throw Error('compatible intersection');
   final.push([i,'intersection',s,j,overlap]);
 }else if(why[0]==='known signed axis'){
   const [,a,t,u]=why;if(ledger.R.get(a)!==u||u===t||!row.signs.some(([x,y])=>a===x&&t===y))throw Error('no mismatch');
   final.push([i,'signed mismatch',a,t,u]);
 }else if(why[0]==='three collinear compulsory short directions'){
   const [,a,b,c]=why,zero=new Set([...ledger.R,...row.signs].filter(x=>x[1]===0).map(x=>x[0]));
   if(![a,b,c].every(x=>zero.has(x))||new Set([a,b,c]).size!==3||![ctx.projective(ctx.plus(a,b)),ctx.projective(ctx.minus(a,b))].includes(c))throw Error('no cap clash');
   final.push([i,'cap',a,b,c]);
 }else throw Error('unknown geometry exclusion '+why[0]);
}
const physical=new Map;
for(let f=0;f<3481&&physical.size<needs.size;f++){
  let pos=[];for(let x=0;x<2187;x++)if(ledger.F[2187*f+x]===1)pos.push(x);
  for(let i=1;i<pos.length;i++)for(let j=0;j<i;j++){const x=pos[i],y=pos[j],d=ctx.projective(ctx.minus(x,y));
    for(const [k,t] of witnesses.get(d)||[]){if(physical.has(k))continue;const z=ctx.minus(t,ctx.plus(x,y));
       if(ledger.F[2187*f+z]===2){if(ctx.key(x,y,z)!==k)throw Error('coordinate key mismatch');physical.set(k,[f,x,y,z]);}}
  }
}
if(physical.size!==needs.size)throw Error('missing direct physical trace');
const next=new Uint32Array(ledger.K.length),positive=[];for(let i=0;i<ledger.K.length;i++){if(ledger.F[i]===1)positive.push(i);if(ledger.K[i]!==i){next[i]=next[ledger.K[i]];next[ledger.K[i]]=i+1;}}
const terminal=[];
for(const j of children){const paths=[childDir+'/'+id+'_'+m+'-'+j+'.json',childDir+'/'+m+'-'+j+'.json'];const p=paths.find(existsSync);if(!p)continue;const rr=JSON.parse(readFileSync(p)).result;
 if(rr.hist.length===0&&['signed membership clash','opposite incidences in equal translated planes'].includes(rr.verdict)){const w=minimalWitness(ctx,ledger,index.get(j),rr.terminal,denied,positive,next);terminal.push([j,w]);}
}
const rec={sponsor:[7,2971],parent:[5,id],required_native_mark:m,original_required_eligible_ids:[...allowed].sort((a,b)=>a-b),projection_sha256:hash(readFileSync(projectionFile)),parent_conditional_flags_sha256:hash(ledger.F),parent_conditional_equivalences_sha256:hash(Buffer.from(ledger.K.buffer)),preexisting_denied_sha256:hash(denied),rejected_by_projection:final.sort((a,b)=>a[0]-b[0]),actual_signed_physical_points:[...physical].sort((a,b)=>a[0]-b[0]),eligible_after_projection:children,child_coordinate_certificates:terminal,explicitly_exhausted:terminal.length===children.length};
writeFileSync(out,JSON.stringify(rec)+'\n');console.log(JSON.stringify([id,m,combined.length,final.length,physical.size,children,terminal.map(q=>q[0]),rec.explicitly_exhausted]));
