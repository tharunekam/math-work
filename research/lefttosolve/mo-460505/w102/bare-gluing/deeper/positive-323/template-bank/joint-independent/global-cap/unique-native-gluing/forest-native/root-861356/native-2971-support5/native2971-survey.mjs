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
function parentProjection(ctx,ledger,base,catalogue,selected,denied){
 const N=2187,R=ledger.R,blocked=denied.slice(),A=ctx.add,ng=ctx.neg;
 const diff=new Uint16Array(N*N);for(let x=0;x<N;x++)for(let y=0;y<N;y++){let ar=A[x*N+ng[y]];diff[x*N+y]=Math.min(ar,ng[ar]);}
 const set=k=>{blocked[k>>>3]|=1<<(k%8);},test=k=>!!(blocked[k>>>3]&(1<<(k%8)));
 let pairs=0;for(let f=0;f<3481;f++){let pos=[],out=[];for(let x=0;x<N;x++){let v=ledger.F[f*N+x];if(v===1)pos.push(x);if(v===2)out.push(x);}for(let i=1;i<pos.length;i++)for(let j=0;j<i;j++){let x=pos[i],y=pos[j],pre=N*ctx.plus(x,y),d=N*diff[x*N+y];for(let z of out){let t=A[pre+z];set(d+t);set(N*diff[x*N+z]+t);set(N*diff[y*N+z]+t);}pairs+=out.length;}}
 const fixedModels=selected.map(([s,id])=>base.groups[s].find(r=>r.id===id)),fixedZero=[...R].filter(pair=>!pair[1]).map(pair=>pair[0]),fail=[],counts=[],ids=[];
 function reason(row){
   for(const q of fixedModels){
     if(row.s===q.s)return row.id===q.id?null:['different model on fixed native mark',q.id];
     let same=row.signs.filter(([a])=>q.signs.some(x=>x[0]===a));
     if(same.length===13&&row.signs.every(([d,t])=>q.signs.some(x=>x[0]===d&&x[1]===t)))continue;
     if(same.length>1||same.some(([d,t])=>t||q.signs.find(x=>x[0]===d)[1]))return ['forbidden projective intersection',q.s,q.id,same];
   }
   for(const [a,t]of row.signs)if(R.has(a)&&R.get(a)!==t)return ['known signed axis',a,t,R.get(a)];
   const hit=row.cells.find(test);if(hit!==undefined)return ['inside-inside-exterior or prior signed exclusion',hit];
   const shorts=[...new Set(fixedZero.concat(row.signs.filter(x=>x[1]===0).map(x=>x[0])))],S=new Set(shorts);
   for(let i=1;i<shorts.length;i++)for(let j=0;j<i;j++){let x=shorts[i],y=shorts[j];for(const z of [ctx.projective(ctx.plus(x,y)),ctx.projective(ctx.minus(x,y))])if(S.has(z))return ['three collinear compulsory short directions',x,y,z];}
   return null;
 }
 for(let s=0;s<36;s++){let orig=new Set(catalogue[s]),keep=[],h={};for(let r of base.groups[s]){if(!orig.has(r.id))continue;let why=reason(r);if(why){h[why[0]]=(h[why[0]]||0)+1;fail.push([s,r.id,why]);}else keep.push(r.id);}counts.push(h);ids.push(keep.sort((a,b)=>a-b));}
 let order=ids.map((a,s)=>[s,a.length]).filter(([s])=>!selected.some(z=>z[0]===s)).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);return{ids,order,removed:fail,counts,pairs,physical_mask_sha256:hash(blocked)};
}
const records=Object.fromEntries(Object.entries(sources).map(([k,[pin,p]])=>[k,pinned(pin,p)]));
records.classShards=records.classes.shards.map(s=>pinned(s.commit,"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/"+s.file));
records.specificShards=records.class2971.parts.map(s=>pinned(s.commit,s.file));
const base=assemble(records,inflate,hash),ctx=coordinateTables();
const denied=branchMask(ctx,records,inflate,base);


const id=Number(process.argv[2]),dir=process.argv[3]||'survey',cap=Number(process.argv[4]||64);
if(!records.necessary.native_ids[5].includes(id)||!Number.isInteger(cap)||cap<1)throw Error('unregistered support-5 root or invalid branch budget');
mkdirSync(dir,{recursive:true});const name=dir+'/5-'+id;mkdirSync(name,{recursive:true});
const statusSha=hash(base.F),maskSha=hash(denied);
function write(path,d){const bytes=JSON.stringify(d)+'\n';if(existsSync(path)){if(readFileSync(path,'utf8')!==bytes)throw Error('inconsistent restart '+path);}else writeFileSync(path,bytes,{flag:'wx'});}
function ready(out,selected){return out.status_sha256===statusSha&&out.signed_filter_sha256===maskSha&&JSON.stringify(out.result.selected)===JSON.stringify(selected);}
function terminal(v){return !['bounded fixed point','stage limit'].includes(v);}
const root=runCase(ctx,base,id,[],denied,8,true);
const selected=root.selected,ledger=root.ledger;delete root.ledger;
write(name+'/parent.json',{status_sha256:statusSha,signed_filter_sha256:maskSha,result:root});
if(terminal(root.verdict)){console.log(JSON.stringify([id,'excluded by parent',root.verdict]));process.exit(0);}
if(!ledger){console.log(JSON.stringify([id,'parent bounded with no stable ledger']));process.exit(0);}
const projection=parentProjection(ctx,ledger,base,records.necessary.native_ids,selected,denied),mark=projection.order[0][0],options=projection.ids[mark];
write(name+'/projection.json',projection);
let excluded=0,open=0,tested=0;
for(const i of options){const path=name+'/'+mark+'-'+i+'.json',combined=[...selected,[mark,i]];let out;
 if(existsSync(path)){out=JSON.parse(readFileSync(path,'utf8'));if(!ready(out,combined))throw Error('inconsistent restart '+path);}
 else{if(tested>=cap)break;out={status_sha256:statusSha,signed_filter_sha256:maskSha,result:runCase(ctx,ledger,id,[[mark,i]],denied,8)};write(path,out);tested++;}
 terminal(out.result.verdict)?excluded++:open++;
}
write(name+'/through-'+(excluded+open)+'.json',{physical_input:statusSha,mask:maskSha,selected,mark,options,covered:excluded+open,excluded,unclassified:options.length-excluded,exhausted:excluded===options.length});
console.log(JSON.stringify([id,'necessary mark',mark,options.length,'excluded',excluded,'open or untested',options.length-excluded]));
