import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const base=path.resolve(path.dirname(fileURLToPath(import.meta.url)));
let corpus=base;
while(path.basename(corpus)!=='positive-323'){const next=path.dirname(corpus);if(next===corpus)throw Error('run inside the specimen 323 archive');corpus=next}
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const sha256=b=>createHash('sha256').update(b).digest('hex');
const N=2187;
const tile=new Uint16Array(81*81);
for(let i=0;i<81;i++)for(let j=0;j<81;j++)for(const k of [1,3,9,27])tile[81*i+j]+=(Math.floor(i/k)+Math.floor(j/k))%3*k;
const add=(i,j)=>tile[i%81*81+j%81]+81*tile[Math.floor(i/81)*81+Math.floor(j/81)];
const neg=Array.from({length:N},(_,i)=>add(i,i));
const sub=(x,y)=>add(x,neg[y]);
const rep=x=>Math.min(x,neg[x]);
const fam=(d,s)=>Math.min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s;
function original(sample){let out=new Map([[1,0]]);for(const triple of sample.specification){const ps=triple.map((i,j)=>3*parseInt(sample.rows[i].join(''),3)+(sample.phases[i]+Number(j===2))%3),s=ps.reduce(add,0);for(let j=0;j<3;j++)for(let k=0;k<j;k++){let d=rep(sub(ps[j],ps[k]));if(out.has(d)&&out.get(d)!==s)throw Error('root mismatch');out.set(d,s)}}if(out.size!==109)throw Error('root count');return out}
function signedPlane(raw,labels,baseKeys,record){
 const state=new Uint8Array(raw),uses=new Uint8Array(N),events=[];
 const pars=[...labels].map(([d,t])=>[d,t,baseKeys.has(fam(d,t))?0:1]);
 for(let round=0;round<N;round++){
  let changed=0;for(let x=0;x<N;x++)if(state[x]===1){
   for(const [d,t,need] of pars)for(const delta of [d,neg[d]]){
    const y=add(x,delta),z=sub(t,add(x,y));if(y>=z)continue;
    for(const [u,v] of [[y,z],[z,y]]){if(!state[u])continue;
     if(state[v]!==0&&state[u]!==state[v])return {conflict:[x,u,v,d,t,state[u],state[v]],state,uses,events};
     if(!state[v]){state[v]=state[u];uses[v]=uses[x]|uses[u]|need;if(record)events.push([x,u,v,d,t,state[v]]);changed++}
    }
   }
  }if(!changed)break;
 }
 const inside=[];for(let i=0;i<N;i++)if(state[i]===1)inside.push(i);
 return {state,uses,events,inside}
}

const b64in=s=>Uint8Array.from(Buffer.from(s,'base64')),b64out=a=>Buffer.from(a).toString('base64');
function extendedBasis(sample,roots){
 const signs=original(sample);for(const h of roots){const d=Math.floor(h/N),s=h%N;for(const a of [d,rep(add(d,s)),rep(sub(d,s))]){if(signs.has(a)&&signs.get(a)!==s)throw Error('incompatible roots');signs.set(a,s)}}
 const incident=[];for(let x=0;x<N;x++){const pairs=new Set,flat=[];for(const [d,s] of signs)for(const dx of [d,neg[d]]){let y=add(x,dx),z=sub(s,add(x,y));if(y>z)[y,z]=[z,y];if(x===y||x===z||y===z)throw Error('degenerate triple');const key=y*N+z;if(!pairs.has(key)){flat.push(y,z);pairs.add(key)}}incident.push(flat)}return {signs,incident};
}
function recoverRows(raw,model,history,marks){
 const subset=new Set(marks);for(const wave of history.stages)for(const e of wave.transfers){subset.add(e.f);subset.add(e.g)}
 const rows=new Map([...subset].map(f=>[f,raw.slice(f*N,(f+1)*N)])),baseKeys=new Set([...model.signs].map(v=>fam(...v)));
 for(const wave of history.stages){for(const f of subset){const r=signedPlane(rows.get(f),model.signs,baseKeys,false);if(r.conflict)throw Error('bad antecedent');rows.set(f,r.state)}
 for(const e of wave.transfers){const a=rows.get(e.f),b=rows.get(e.g);if(!e.common.every(x=>a[x]===1&&b[sub(x,e.d)]===1))throw Error('invalid equality');if(e.common.length===3){const [u,v,w]=e.common;if(!model.signs.has(e.signed_axis)||model.signs.get(e.signed_axis)===add(u,add(v,w))||![rep(sub(u,v)),rep(sub(v,w)),rep(sub(w,u))].includes(e.signed_axis))throw Error('invalid noncollinearity')}
 let pos=0,out=0;for(let x=0;x<N;x++){const y=sub(x,e.d),p=a[x],q=b[y];if(p&&q&&p!==q)throw Error('opposites before scan');if(p&&!q){b[y]=p;pos+=p===1;out+=p===2}if(q&&!p){a[x]=q;pos+=q===1;out+=q===2}}if(pos!==e.new_inside||out!==e.new_outside)throw Error('invalid earlier transfer');}}
 return rows;
}
function extensionProof(input,key,model){
 const a=Math.floor(key/N),s=key%N,axes=[...new Set([a,rep(add(a,s)),rep(sub(a,s))])],state=new Uint8Array(input),source=new Int32Array(N).fill(-1),events=[],positives=[];
 for(let i=0;i<N;i++)if(state[i]===1)positives.push(i);const fixed=positives.length;
 let terminal=null;
 const edge=(x,y,z)=>{const u=state[y],v=state[z];if(!u&&!v)return;if(u&&v){if(u!==v)terminal={kind:1,points:[x,y,z]};return}
  const old=u?y:z,nov=u?z:y,t=state[old];state[nov]=t;source[nov]=events.length;events.push([x,old,nov]);if(t===1){positives.push(nov);if(positives.length>27)terminal={kind:2,points:positives.slice(0,28)}}};
 function newEdges(x){for(const axis of axes){if(terminal)break;for(const delta of [axis,neg[axis]]){let y=add(x,delta),z=sub(s,add(x,y));if(y<z)edge(x,y,z);if(terminal)break}}}
 // The base ledger is already closed. On the first pass only the proposed family can add information.
 for(let k=0;k<fixed&&!terminal;k++)newEdges(positives[k]);if(!terminal&&!events.length)return null;
 while(!terminal){let before=events.length;for(let k=0;k<positives.length&&!terminal;k++){
  const x=positives[k],old=model.incident[x];for(let i=0;i<old.length&&!terminal;i+=2)edge(x,old[i],old[i+1]);if(!terminal)newEdges(x);
 }if(events.length===before)break}
 if(!terminal)return null;
 const needed=new Set;
 function ancestors(p){let i=source[p];if(i<0||needed.has(i))return;needed.add(i);ancestors(events[i][0]);ancestors(events[i][1]);}
 for(const x of terminal.points)ancestors(x);
 return {kind:terminal.kind,points:terminal.points,derivation:[...needed].sort((a,b)=>a-b).map(i=>events[i])};
}
function searchMark(row,f,known,absolute,model){
 const inside=[];for(let i=0;i<N;i++)if(row[i]===1)inside.push(i);const eligible=new Set;
 const allowed=(d,s)=>!((absolute[(N*d+s)>>3]>>((N*d+s)&7))&1)&&(!model.signs.has(d)||model.signs.get(d)===s);
 for(let i=0;i<inside.length;i++)for(let j=0;j<i;j++){
 const d=rep(sub(inside[i],inside[j]));for(let s=0;s<N;s++){if(s===d||s===neg[d]||model.signs.get(d)===s)continue;let a=rep(add(d,s)),b=rep(sub(d,s)),h=fam(d,s);if(!known.has(h)&&allowed(d,s)&&allowed(a,s)&&allowed(b,s))eligible.add(h)}
 }
 const stats={clashing_flags:0,overfull:0,signed_joins:0,max_derived_joins:0},raw=[],rejected=[];
 function put(n){while(n>=128){raw.push(128|n%128);n=Math.floor(n/128)}raw.push(n)}
 let prev=0;for(const h of [...eligible].sort((a,b)=>a-b)){const proof=extensionProof(row,h,model);if(!proof)continue;
 put(h-prev);prev=h;rejected.push(h);put(proof.kind);put(proof.derivation.length);for(const event of proof.derivation)for(const x of event)put(x);for(const x of proof.points)put(x);
 if(proof.kind===1)stats.clashing_flags++;else stats.overfull++;stats.signed_joins+=proof.derivation.length;stats.max_derived_joins=Math.max(stats.max_derived_joins,proof.derivation.length);
 }
 const bytes=Uint8Array.from(raw);
 return {keys:rejected,receipt:{marked_plane:f,initial_marked_flags_sha256:sha256(row),eligible_signed_families:eligible.size,new_rejections:rejected.length,statistics:stats,encoding:'Sorted family-key ULEB128 difference from zero, code 1 for opposite endpoint flags or 2 for a 28-point excess, number of derived triple steps, that many (known inside anchor, previously labelled point, new point) triples, then 3 or 28 terminal points. All fields unsigned LEB128.',rows_sha256:sha256(bytes),encoded:b64out(bytes)}}
}
function knownKeys(prior,cap){
 const set=new Set;let key=0,delta=0,scale=1;for(const u of b64in(prior.all)){delta+=(u&127)*scale;if(u&128)scale*=128;else{key+=delta;set.add(key);scale=1;delta=0}}if(set.size!==50594||scale!==1)throw Error('invalid predecessor');const data=b64in(cap.projected_rows_base64),view=new DataView(data.buffer,data.byteOffset,data.byteLength);if(sha256(data)!==cap.projected_rows_sha256)throw Error('invalid capacity data');for(let i=0;i<data.length;i+=20)set.add(view.getUint32(i,true));if(set.size!==50977)throw Error('wrong capacity union');return set;
}
const [output,...requested]=process.argv.slice(2);
const marks=requested.map(Number);if(!output||!marks.length||new Set(marks).size!==marks.length||marks.some(x=>!Number.isInteger(x)||x<0||x>=3481))throw Error('usage: node check-one-extension.mjs OUTPUT MARK [MARK...]');
const four=read(path.join(base,'translated-final-four-shorts.json')),model=extendedBasis(read(path.join(corpus,'short-domain/direct-census.json')).sample_record,four.root);
const absolute=read(path.join(corpus,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json'));
const mask=inflateSync(Buffer.from(absolute.bitmask_zlib_base64,'base64'));if(sha256(mask)!=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584')throw Error('absolute signed mask');
const flags=new Uint8Array(3481*N);
for(const offset of [0,1150,2300,3450]){
 const data=read(path.join(corpus,'short-domain','bare-physical-flags-'+offset+'.json')),raw=inflateSync(Buffer.from(data.flags_zlib_base64,'base64'));
 if(data.plane_start!==offset||sha256(raw)!==data.sha256||raw.length!==N*data.planes)throw Error('wrong physical block');
 flags.set(raw,offset*N);
}
const overlay=read(path.join(corpus,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
if(sha256(flags)!==overlay.baseline_sha256)throw Error('bare checksum');
for(const point of overlay.new_exterior_indices){if(flags[point])throw Error('overlapping overlay');flags[point]=2}
if(sha256(flags)!=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea')throw Error('point polarity checksum');

const known=knownKeys(read(path.join(base,'translated-and-native-union.json')),read(path.join(base,'plane-capacity.json')));
const recent=read(path.join(base,'second-family-union.json'));if(recent.conditional_families!==55077||recent.union_mask_sha256!=='cbe5b4f560d4e108ccd66475ce665c1cbb34925645ae7d952947ebbbcebb6d19')throw Error('unexpected rooted frontier');
let previous=0,delta=0,scale=1;const pinned=new Set;
for(const u of b64in(recent.all_keys)){delta+=(u&127)*scale;if(u&128)scale*=128;else{if(delta<=0)throw Error('invalid sorted list');previous+=delta;pinned.add(previous);delta=0;scale=1}}
if(scale!==1||pinned.size!==55077||[...known].some(h=>!pinned.has(h)))throw Error('earlier family list is incomplete');
const combined=new Uint8Array(mask);for(const key of pinned){let d=Math.floor(key/N),s=key%N;for(const a of new Set([d,rep(add(d,s)),rep(sub(d,s))])){let j=a*N+s;if(combined[j>>3]&(1<<(j&7)))throw Error('overlapping signed cell');combined[j>>3]|=1<<(j&7)}known.add(key)}
if(sha256(combined)!==recent.union_mask_sha256)throw Error('rooted frontier digest');
const rows=recoverRows(flags,model,four.stage_history,marks);
const packets=[];for(const f of marks){const r=searchMark(rows.get(f),f,known,mask,model);packets.push(r.receipt);for(const h of r.keys)known.add(h);}
fs.writeFileSync(output,JSON.stringify({root:four.root,prior:'2783a74cd881763d3d98d322d3c27928e0f55428',marks,packets,total_after:known.size})+'\n',{flag:'wx'});
