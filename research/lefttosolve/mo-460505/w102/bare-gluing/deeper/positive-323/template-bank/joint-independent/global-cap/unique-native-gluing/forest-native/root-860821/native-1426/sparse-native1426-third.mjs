import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {readFileSync,writeFileSync,renameSync,existsSync,mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import path from 'node:path';
const hash=b=>createHash('sha256').update(b).digest('hex');
const inf=(text,length)=>{const b=inflateSync(Buffer.from(text,'base64'));assert.equal(b.length,length);return new Uint8Array(b);};
const pins={"roster":["29404cd6ed5e1e34980068ddb9c6af26f12ac82e","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"],"classes":["d6251ffecd94f019b9adf77e07b5fc4aeaef88a6","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/manifest.json"],"f0":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json"],"f1":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-1150.json"],"f2":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-2300.json"],"f3":["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-3450.json"],"absoluteBefore":["5594fab683c4d9397e41983e7f917f244523ef39","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-665340.json"],"audit":["f8ef28bee46435fdf11ad1b202cf4a963d89ccb7","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/verified-665394-native.json"],"sharedD57":["82fab383bdcaab3436e4825b4af8b9c6728a1054","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/vector-1297-57-shared-pencil-mask.json"],"start":["e6e0445e376f86fb31e50ce8c4de4deebdd6f41f","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/initial-160-native19.json"],"strongRoot":["dc1a031e07af9e86910d335c42684c9e24fca916","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/native1426-full-signed-mask.json"],"newBare":["17351369f123a1fc65d355cdb2798e9b396d1c50","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-signed-665409.json"]};
const loadGit=(pin,p)=>JSON.parse(execFileSync('git',['show',pin+':'+p],{maxBuffer:24<<20,encoding:'utf8'}));
const records=Object.fromEntries(Object.entries(pins).map(([k,[pin,p]])=>[k,loadGit(pin,p)]));
records.classShards=records.classes.shards.map(s=>loadGit(s.commit,path.posix.join(path.posix.dirname(pins.classes[1]),s.file)));
const priorNativeIds=[[11,209],[11,211],[11,229],[11,231],[11,2577],[11,2578],[11,2579],[11,2580],[11,3693],[11,3694],[11,3695],[11,3696],[19,1349],[19,1350],[19,4517],[31,1121],[31,1122],[31,1265],[31,1266],[31,1267],[31,1268],[33,4109],[33,4110],[19,2815],[19,4225]];
function assemble(records,inflate,sha){
 const N=2187,L=3481*N,pack=records.roster,b=inflate(pack.grouped_zlib_base64,pack.grouped_bytes),view=new DataView(b.buffer,b.byteOffset,b.byteLength),negative=new Uint16Array(N);
 for(let i=1;i<N;i++)negative[i]=(3-i%3)%3+3*negative[Math.floor(i/3)];let i=0;const byte=()=>b[i++],word=()=>{let n=view.getUint16(i,true);i+=2;return n;},long=()=>{let n=view.getUint32(i,true);i+=4;return n;},groups=[];
 for(let s=0;s<36;s++){if(byte()!==s)throw Error('support mismatch');const gs=word(),g=[];for(let h=0;h<gs;h++){let axes=Array.from({length:13},word),rows=word();for(let r=0;r<rows;r++){let id=word(),totals=[0,...Array.from({length:3},()=>{let tag=byte(),a=axes[tag&15];return tag&16?negative[a]:a;})],codes=long(),signs=axes.map((d,k)=>[d,totals[(codes>>>(2*k))&3]]);let cells=totals.slice(1).map(t=>N*Math.min(...signs.filter(x=>x[1]===t).map(x=>x[0]))+t).concat(signs.filter(x=>!x[1]).map(x=>N*x[0]));g.push({s,id,signs,cells});}}groups.push(g);}if(i!==b.length)throw Error('native file length');
 function integers(u){let a=[],d=0,m=1;for(let c of u){d+=(c&127)*m;if(c<128){a.push(d);d=0;m=1;}else m*=128;}if(m!==1)throw Error('truncated integer');return a;}
 const K=new Uint32Array(L);for(let j=0;j<L;j++)K[j]=j;
 for(let sh of records.classShards){let u=inflate(sh.zlib_base64,sh.uncompressed_bytes);if(sha(u)!==sh.uncompressed_sha256)throw Error('bare class part');let a=integers(u),i=0,old=0;while(i<a.length){old+=a[i++];let c=a[i++],src=old;while(c--){src+=a[i++];if(K[src]!==src||src<=old)throw Error('class overlap');K[src]=old;}}}
 if(sha(new Uint8Array(K.buffer))!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')throw Error('bare class map');
 const F=new Uint8Array(L);for(let j=0;j<4;j++){let f=records['f'+j];F.set(inflate(f.flags_zlib_base64,N*f.planes),N*f.plane_start);}
 if(sha(F)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('bare physical flags');
 for(let j=0;j<L;j++)if(K[j]===4586){if(F[j]===1)throw Error('incompatible P1 bare exclusion');F[j]=2;} 
 let R=new Map([[1,0]]);for(let g of groups){let common=g[0].cells.find(k=>g.every(r=>r.cells.includes(k)));if(!common)throw Error('missing native sign');for(let [d,t]of g[0].signs)if(t===common%N)R.set(d,t);}if(R.size!==109)throw Error('original table');for(let e of groups[7].find(r=>r.id===1426).signs)R.set(...e);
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
function runCase(ctx,base,id,other,abstractMask,maxStages=6,returnLedger=false){
 const N=2187,L=base.F.length,R=new Map(base.R),selected=[[7,1426],...other],hist=[],otherRows=[];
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
const ctx=coordinateTables(),base=assemble(records,inf,hash);
const absolute=inf(records.absoluteBefore.bitmask_zlib_base64,597872),post=records.audit.independent_python;
for(const k of [...post.unaries,...post.lost.map(x=>x.key)]){const t=k%2187,d=(k-t)/2187;for(const a of [d,ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t))]){const z=a*2187+t;absolute[z>>>3]|=1<<(z%8);}}
assert.equal(hash(absolute),post.final_absolute_sha256);
const rejected=new Set(priorNativeIds.concat([1767,1768,3459,3460,3527,3825,3826].map(id=>[5,id]),post.deaths.map(x=>x.slice(0,2)),[[7,2971]]).map(([s,i])=>s*8192+i));
base.groups=base.groups.map(g=>g.filter(r=>!rejected.has(8192*r.s+r.id)&&!r.cells.some(k=>absolute[k>>>3]&(1<<(k%8)))));
const originalDomains=base.groups.map(g=>g.map(r=>r.id).sort((a,b)=>a-b));assert.equal(originalDomains.flat().length,59509);
const d57=inf(records.sharedD57.bitmask_zlib_base64,absolute.length);
assert.equal(hash(d57),records.sharedD57.bitmask_sha256);const denied=absolute.map((v,i)=>v|d57[i]);

function checkProjection(ctx,ledger,parent,m,allowed,children,other,denied){
 const union=[...children,...other.map(r=>r[1])].sort((a,b)=>a-b);
 if(JSON.stringify(union)!==JSON.stringify([...allowed].sort((a,b)=>a-b)))throw Error('incomplete obligatory mark labels');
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

 return {primary:parent.selected,mark:m,original_options:allowed,open:children,rejects:final.sort((a,b)=>a[0]-b[0]),two_interiors_and_exterior:[...physical].sort((a,b)=>a[0]-b[0])};
}

function attemptSparse(ctx,base,row,terminal,denied,positive,next){
 const N=2187,{F,K}=base,R=new Map(base.R);for(const s of row.signs)R.set(...s);
 const added=row.signs.filter(([d])=>!base.R.has(d)),known=new Map,queue=[];let clash;
 const value=q=>F[q]||known.get(q)?.status||0;
 function force(a,b,e){const u=value(a),v=value(b);if(!u||v===u||clash)return;if(v){clash=[a,b,e];return;}known.set(b,{status:u,from:a,edge:e});if(u===1)for(let i=b;i>=0;i=next[i]-1)queue.push(i);}
 function anchor(i,laws){const x=i%N,off=i-x;for(const [d,t] of laws)for(const v of [d,ctx.neg[d]]){const y=ctx.plus(x,v),z=ctx.minus(t,ctx.plus(x,y)),a=K[off+y],b=K[off+z];if(a===b)continue;const u=value(a),w=value(b);if(u&&u!==w)force(a,b,[i,y,z]);else if(w&&!u)force(b,a,[i,y,z]);if(clash)return;}}
 let count;do{count=known.size;for(const i of positive){anchor(i,added);if(clash)break;}for(let n=0;n<queue.length&&!clash;n++)anchor(queue[n],R);}while(!clash&&count!==known.size);
 let inputs=new Map,trace=[],done=new Set;
 function prove(k){if(done.has(k))return;if(F[k]){inputs.set(k,F[k]);done.add(k);return;}let r=known.get(k);if(!r)throw Error('missing endpoint '+row.id+'/'+k);
 prove(K[r.edge[0]]);prove(r.from);trace.push([...r.edge,r.from,k,r.status]);done.add(k);}
 if(!clash&&!terminal){
  const flags=F.slice();for(const [k,r]of known)for(let i=k;i>=0;i=next[i]-1)flags[i]=r.status;
  const result=normalizeTriples(ctx,flags,F,R,k=>!!(denied[k>>>3]&(1<<(k%8))));
  if(result.terminal)terminal=result.terminal;else return null;
 }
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
function replaySparse(ctx,ledger,mark,certificate,denied){
 const n=2187,known=new Map(),row=ledger.groups[mark].find(r=>r.id===certificate.id),laws=new Map(ledger.R);
 if(!row)throw Error('native row absent');for(const [d,t]of row.signs){if(laws.has(d)&&laws.get(d)!==t)throw Error('signed clash in selected tables');laws.set(d,t);}
 for(const [k,status]of certificate.base_facts){if((status!==1&&status!==2)||ledger.K[k]!==k||ledger.F[k]!==status||known.has(k))throw Error('unfounded initial status');known.set(k,status);}
 function check(a,b,edge){const [anchor,y,z]=edge,h=anchor%2187,beg=anchor-h;
  if(!(y>=0&&y<2187&&z>=0&&z<2187)||new Set([h,y,z]).size!==3||known.get(ledger.K[anchor])!==1)throw Error('invalid positive line anchor');
  const diff=ctx.projective(ctx.minus(h,y)),sum=ctx.plus(h,ctx.plus(y,z));if(laws.get(diff)!==sum)throw Error('unjustified line sum');
  const ia=ledger.K[beg+y],ib=ledger.K[beg+z];if(!((a===ia&&b===ib)||(a===ib&&b===ia)))throw Error('wrong congruence classes');
 }
 for(const [q,y,z,a,b,v]of certificate.trace){check(a,b,[q,y,z]);if(!known.has(a)||known.get(a)!==v||(known.has(b)&&known.get(b)!==v))throw Error('unfounded transfer');known.set(b,v);}
 const [tag,...args]=certificate.terminal;
 if(tag==='line'){const [a,b,e]=args;check(a,b,e);if(!known.has(a)||!known.has(b)||known.get(a)===known.get(b))throw Error('no line contradiction');}
 else if(tag==='planes'){const [f,g,s,pts,why,separation]=args,truth=(p,x)=>known.get(ledger.K[n*p+x]);if(new Set(pts).size!==pts.length||pts.length<3||pts.some(x=>truth(f,x)!==1||truth(g,ctx.minus(x,s))!==1))throw Error('missing common points');
  const [h,x,k,y]=separation;if(truth(h,x)!==1||truth(k,y)!==2||!((h===f&&k===g&&ctx.minus(x,s)===y)||(h===g&&k===f&&ctx.plus(x,s)===y)))throw Error('separation witness fails');
  if(pts.length===3){const [a,b,c]=pts,key=ctx.key(a,b,c);
   const expected=ctx.plus(a,ctx.plus(b,c)),dirs=[[a,b],[a,c],[b,c]].map(([x,y])=>ctx.projective(ctx.minus(x,y)));
   if(!(denied[key>>>3]&(1<<(key%8)))&&!dirs.some(d=>laws.has(d)&&laws.get(d)!==expected))throw Error('line remains possible');}
 }else throw Error('unknown terminal');
 return {id:row.id,native_mark:mark,parent_ledger_literals:certificate.base_facts.length,signed_joins:certificate.trace.length+Number(tag==='line'),proof:tag};
}
const root=runCase(ctx,base,1426,[],denied,8,true).ledger,rm=records.strongRoot,ba=records.newBare,aa=inf(rm.bitmask_zlib_base64,597872),bb=inf(ba.bitmask_zlib_base64,597872),mask=aa.map((x,i)=>x|bb[i]);
function screen(id,m,ids){
 const p=runCase(ctx,root,1426,[[19,id]],mask,8,true).ledger;if(!p)throw Error('secondary missing');
 const set=parentProjection(ctx,p,base,records.start.native_ids,[[7,1426],[19,id]],mask),[actual]=set.order[0];if(actual!==m||JSON.stringify(ids)!==JSON.stringify(set.ids[m]))throw Error('input mandatory coverage differs');
 const next=new Uint32Array(p.K.length),positive=[];for(let i=0;i<p.K.length;i++){if(p.F[i]===1)positive.push(i);if(p.K[i]!==i){next[i]=next[p.K[i]];next[p.K[i]]=i+1;}}
 const rows=new Map(p.groups[m].map(r=>[r.id,r])),proofs=[],open=[];for(const j of ids){
  const cert=attemptSparse(ctx,p,rows.get(j),null,mask,positive,next);if(cert){const scalar=replaySparse(ctx,p,m,cert,mask);proofs.push([j,cert,scalar]);}else open.push(j);}
 return{native7:1426,native19:id,mark:m,eligible:ids,qualified_base_sha256:hash(mask),secondary_flags_sha256:hash(p.F),secondary_classes_sha256:hash(new Uint8Array(p.K.buffer)),proofs,open,complete:open.length===0};
}
const [parentPath,output]=process.argv.slice(2);
if(!parentPath||!output)throw Error('usage: node sparse-native1426-third.mjs parent-projection.json output.json');
const p=JSON.parse(readFileSync(parentPath)),id=p.selected[0][1];assert.deepEqual(p.selected,[[19,id]]);
const rec=screen(id,p.m,p.ids);writeFileSync(output,JSON.stringify(rec)+'\n');
console.log(JSON.stringify({native19:id,mark:rec.mark,candidates:rec.eligible.length,verified:rec.proofs.length,open:rec.open}));
