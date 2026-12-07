import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import assert from 'node:assert/strict';
const read=(ref,path)=>JSON.parse(execFileSync('git',['show',ref+':'+path],{encoding:'utf8',maxBuffer:24<<20}));
const sha=x=>createHash('sha256').update(x).digest('hex');
const inflate=(b64,size)=>{const v=inflateSync(Buffer.from(b64,'base64'));assert.equal(v.length,size);return new Uint8Array(v)};
function physicalReplay(packets,planned,shards,physical,absolute,sha,inflate){
 const N=2187,P=N*3481,F=new Uint8Array(P),K=Uint32Array.from({length:P},(_,i)=>i);
 for(const s of physical)F.set(inflate(s.flags_zlib_base64,s.planes*N),s.plane_start*N);
 for(const q of shards){const u=inflate(q.zlib_base64,q.uncompressed_bytes);if(sha(u)!==q.uncompressed_sha256)throw Error('class part');let off=0;
 function read(){let n=0,p=1;while(off<u.length){let r=u[off++];n+=(r&127)*p;if(r<128)return n;p*=128;}throw Error('short integer');}
 let rep=0;while(off<u.length){rep+=read();let x=rep,count=read();for(let j=0;j<count;j++){x+=read();if(x<=rep||K[x]!==x)throw Error('duplicate class');K[x]=rep;}}}
 if(sha(F)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'||sha(new Uint8Array(K.buffer))!=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')throw Error('baseline labels');
 const neg=inflate(absolute.bitmask_zlib_base64,597872);if(sha(neg)!==absolute.bitmask_sha256)throw Error('invalid old mask');
 function op(a,b,sgn){let c=0;for(let j=0,p=1;j<7;j++,p*=3){c+=p*((a%3+sgn*(b%3)+6)%3);a=Math.floor(a/3);b=Math.floor(b/3)}return c;}
 const plus=(x,y)=>op(x,y,1),minus=(x,y)=>op(x,y,-1),rep=x=>Math.min(x,minus(0,x)),diff=(x,y)=>rep(minus(x,y));
 const sums=(x,y,z)=>plus(x,plus(y,z)),canon=(a,b,c)=>2187*Math.min(diff(a,b),diff(a,c),diff(b,c))+sums(a,b,c);
 const cap=['010000','000010','211222','001000','100000','011111','000000','000100','000001'].map(q=>parseInt(q,3)),ph=[2,2,0,2,0,1,0,0,1];
 const tris='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split(' ');
 const original=new Map([[1,0]]);for(let tr of tris){let a=[...tr].map((i,k)=>3*cap[i]+(ph[i]+Number(k===2))%3),t=sums(...a);for(let k=0;k<3;k++)original.set(diff(a[k],a[(k+1)%3]),t);}if(original.size!==109)throw Error('original109');
 const out=[];
 for(let i=0;i<planned.cases.length;i++){
  const literals=planned.cases[i],origin=planned.origins[i],[first,mark,id]=origin,bundle=packets[first];if(bundle.native19!==first||bundle.mark!==mark)throw Error('wrong source');
  const cert=bundle.proofs.find(e=>e[0]===id)?.[1];if(!cert)throw Error('absent source');
  const signed=new Map(original);for(const k of literals){const a=Math.floor(k/N),t=k%N;for(let d of [a,rep(plus(a,t)),rep(minus(a,t))]){if(signed.has(d)&&signed.get(d)!==t)throw Error('inconsistent input');signed.set(d,t);}}
  const facts=new Map,trace=[],rawFacts=new Map,links=new Set;
  const val=p=>F[p]||facts.get(K[p])?.[0]||0;
  function cite(p){if(F[p])rawFacts.set(p,F[p]);else{let q=facts.get(K[p]);if(!q)throw Error('unfounded fact');if(q[1]!==p)links.add(q[1]+','+p);}}
  const edges=cert.trace.map(v=>v.slice(0,3));if(cert.terminal[0]==='line')edges.push(cert.terminal[3]);let terminal;
  for(let pass=0;pass<=edges.length+1&&!terminal;pass++){
   let changed=false;
   for(let [q,y,z]of edges){const x=q%N,d=q-x,v=sums(x,y,z);if(val(q)!==1||new Set([x,y,z]).size!==3||[[x,y],[y,z],[z,x]].some(([a,b])=>signed.get(diff(a,b))!==v))continue;
    const u=d+y,w=d+z,s=val(u),t=val(w);if(s&&t&&s!==t){cite(q);cite(u);cite(w);terminal=['line',q,y,z];break;}
    if((!s)===(!t))continue;const from=s?u:w,to=s?w:u;cite(q);cite(from);facts.set(K[to],[s||t,to]);trace.push([q,y,z,from,to,s||t]);changed=true;
   }if(!changed)break;
  }
  if(!terminal){const [tag,f,g,shift,common,,sep]=cert.terminal;if(tag!=='planes')throw Error('could not strip line');
   const [A,x,B,y]=sep,coords=common.flatMap(v=>[N*f+v,N*g+minus(v,shift)]);
   if(new Set(common).size!==common.length||common.length<3||coords.some(x=>val(x)!==1)||val(N*A+x)!==1||val(N*B+y)!==2||!((A===f&&B===g&&minus(x,shift)===y)||(A===g&&B===f&&plus(x,shift)===y)))throw Error('unproved plane conflict '+i);
   let why;if(common.length===3){const [a,b,c]=common,k=canon(a,b,c),d=[diff(a,b),diff(b,c),diff(c,a)].find(t=>signed.has(t)&&signed.get(t)!==k%N);if(neg[k>>>3]&(1<<(k%8)))why=['prior_bare_absence',k];else if(d!==undefined)why=['signed_inequality',d,signed.get(d)];else throw Error('missing noncollinearity');}
   for(let j of coords.concat([N*A+x,N*B+y]))cite(j);terminal=['planes',f,g,shift,common,sep,why??null];
  }
  out.push({keys:literals,origin,raw_facts:[...rawFacts].sort((a,b)=>a[0]-b[0]),class_equalities:[...links].map(e=>e.split(',').map(Number)),trace,terminal});
 }return out;
}
function nativeCheck(pack,input,absolute,premises,sha,inflate){
 const n=2187,raw=inflate(pack.grouped_zlib_base64,pack.grouped_bytes),ids=inflate(input.native_zlib_base64,36864),signed=inflate(absolute.bitmask_zlib_base64,597872);if(sha(raw)!==pack.grouped_sha256||sha(ids)!==input.native_sha256||sha(signed)!==absolute.bitmask_sha256)throw Error('wrong source');
 const start=ids.slice(),get=(b,j)=>!!(b[j>>>3]&(1<<(j%8))),v=new DataView(raw.buffer,raw.byteOffset,raw.byteLength);let at=0;
 function num(t){let x=t===1?v.getUint8(at):t===2?v.getUint16(at,true):v.getUint32(at,true);at+=t;return x;}
 function field(a,b,s){let c=0,p=1;for(let j=0;j<7;j++,p*=3){c+=p*((a%3+s*(b%3)+6)%3);a=Math.floor(a/3);b=Math.floor(b/3);}return c;}
 const neg=d=>field(0,d,-1),rep=x=>Math.min(x,neg(x)),arms=(d,t)=>[d,rep(field(d,t,1)),rep(field(d,t,-1))].sort((a,b)=>a-b);
 const own=Array.from({length:36},()=>new Map),counts=Array(36).fill(0),inverse=new Map;
 for(let m=0;m<36;m++){if(num(1)!==m)throw Error('incorrect mark');let count=num(2);
 for(let k=0;k<count;k++){const axes=Array.from({length:13},()=>num(2)),number=num(2);for(let j=0;j<number;j++){const i=num(2),global=m*8192+i,palette=[0];for(let h=0;h<3;h++){let tag=num(1),a=axes[tag%16];palette.push(tag<16?a:neg(a));}const bits=num(4);if(!get(ids,global))continue;counts[m]++;
 const keys=new Set;for(let t=0;t<13;t++){const d=axes[t],a=palette[(bits>>(2*t))&3],key=n*arms(d,a)[0]+a;keys.add(key);}
 for(let key of keys){if(!inverse.has(key))inverse.set(key,new Set);inverse.get(key).add(global);if(!own[m].has(key))own[m].set(key,[]);own[m].get(key).push(i);}
 }}}
 const remove=[],hits=new Map;
 for(const premise of premises){for(const id of inverse.get(premise[0])||[])if(premise.every(k=>inverse.get(k)?.has(id)))hits.set(id,premise);}
 for(const [id,literals]of [...hits].sort((a,b)=>a[0]-b[0])){ids[id>>>3]&=~(1<<(id%8));remove.push([Math.floor(id/8192),id%8192,literals]);}
 function add(k){let d=Math.floor(k/n),t=k%n,plane=arms(d,t);if(!t||d!==plane[0]||new Set(plane).size!==3)throw Error('bad long');for(let a of plane){const j=n*a+t;if(get(signed,j))throw Error('already forbidden');signed[j>>>3]|=1<<(j%8)}return plane;}
 const unaries=premises.filter(c=>c.length===1).map(c=>({k:c[0],axes:add(c[0])})),waves=[];
 const marks=own.map((kv,m)=>{const list=[...kv].filter(([k,rows])=>k%n&&rows.length===counts[m]);if(list.length!==1)throw Error('mark not unique');const k=list[0][0];return arms(Math.floor(k/n), k%n)});
 while(true){const lost=[],newRows=[];
 for(const [m,kv]of own.entries())for(const [k,original]of kv){let d=Math.floor(k/n),t=k%n;if(!t||get(signed,k)||original.some(i=>get(ids,8192*m+i)))continue;let span=[...arms(d,t),rep(t)],match=marks[m].filter(v=>span.includes(v));if(!match.length)continue;lost.push({k,mark:m,previous_rows:original.slice().sort((a,b)=>a-b),shared_native_nonshort:match,arms:add(k)});}
 for(const [k,r]of inverse)if(get(signed,k))for(const id of r){if(get(ids,id)){ids[id>>>3]&=~(1<<(id%8));newRows.push([Math.floor(id/8192),id%8192,k]);}}
 if(lost.length||newRows.length)waves.push({lost,newRows});if(!newRows.length)break;}
 const count=bs=>bs.reduce((sum,b)=>sum+b.toString(2).replaceAll('0','').length,0);
 return {metadata:{source_rows:count(start),unaries,removed:remove,waves,remaining:count(ids),absolute_count:count(signed),native_sha256:sha(ids),absolute_sha256:sha(signed),per_mark:counts.map((_,i)=>count(ids.subarray(i*1024,(i+1)*1024)))},ids,signed};
}

const physical=read(...["446cc3b2c578e36be04c9f0698faa4ae69cdd1f3","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/unconditional-extractions/raw-fifteen-1109.json"]), num=read(...["08eafea20730040b338422b0347f9e27940e9f86","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/unconditional-extractions/fifteen-crosswalk-native59433.json"]);
const flags=[["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-0.json"],["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-1150.json"],["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-2300.json"],["fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/bare-physical-flags-3450.json"]].map(x=>read(...x));
const cls=["d6251ffecd94f019b9adf77e07b5fc4aeaef88a6","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/bare-incidence-classes/manifest.json"];
const shards=read(...cls).shards.map(q=>read(q.commit,cls[1].replace(/[^/]+$/,'')+q.file));
const sources=Object.fromEntries(physical.plan.origins.map(([id])=>[id,read(physical.sparse_inputs,"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426"+'/sparse-third/marked19-'+id+'.json')]));
const signed=read(...num.inputs.old_absolute);
const witnesses=physicalReplay(sources,physical.plan,shards,flags,signed,sha,inflate);
assert.deepEqual(witnesses,physical.witnesses);
const {metadata}=nativeCheck(read(...num.inputs.roster),read(...num.inputs.old_native),signed,physical.plan.cases,sha,inflate);
for(const [k,v] of Object.entries(metadata))assert.deepEqual(v,num[k]);
console.log(JSON.stringify({certificates:witnesses.length,joins:physical.coordinate_joins,source_rows:num.source_rows,removed:num.removed.length,remaining:num.remaining,raw_signed_cells:num.absolute_count,new_native_exclusions:num.waves.flatMap(w=>w.lost).map(r=>r.k),signed_sha256:num.absolute_sha256,native_sha256:num.native_sha256}));
