import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {resolve,join} from 'node:path';
import {pathToFileURL} from 'node:url';
const [studyPath,packetPath]=process.argv.slice(2),study=resolve(studyPath);
const read=p=>JSON.parse(readFileSync(p)),hash=b=>createHash('sha256').update(b).digest('hex'),digest=hash;
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
const {compactPrimary}=await import(pathToFileURL(join(study,'all-vector-190/compact-primary.mjs')));
const {g,bank,flags,primary}=compactPrimary(1664),{N,F,add,sub,rep,opp}=g;
function directPhysical(g,flags,hosts){
 const {N,F,rep,opp,sub,add}=g,T=g.D.slice();for(const host of hosts)for(const[d,t]of host){if(T[d]>=0&&T[d]!==t)throw Error('conflicting signed input');T[d]=T[opp[d]]=t;}
 let added=0;const strengthened=[];
 for(let f=0;f<F;f++){const P=[],have=new Set(),proof=new Map();for(let x=0;x<N;x++)if(flags[f*N+x]===1){have.add(x);P.push(x);}const initial=P.length;
  for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){const x=P[j],y=P[i],d=rep[sub(x,y)],t=T[d];if(t<0)continue;const z=sub(t,add(x,y));if(have.has(z))continue;proof.set(z,[x,y,d,t,z]);have.add(z);P.push(z);
   if(flags[f*N+z]===2||P.length===28){const negative=flags[f*N+z]===2,terminal=negative?[z]:P.slice(0,28),trace=[],used=new Set();const need=v=>{if(used.has(v)||!proof.has(v))return;used.add(v);const q=proof.get(v);need(q[0]);need(q[1]);trace.push(q);};for(const v of terminal)need(v);return {status:'excluded',fragment:f,reason:negative?'exterior':'capacity',terminal,trace};}
  }
  if(P.length>initial){added+=P.length-initial;strengthened.push([f,P.slice(initial)]);}
 }
 return {status:'bounded',additional:added,strengthened};
}
function auditDirect(g,flags,hosts,certificate){const{N,add,sub,rep,opp}=g,T=g.D.slice();for(const H of hosts)for(const[d,t]of H)T[d]=T[opp[d]]=t;const f=certificate.fragment,M=new Set();for(let i=0;i<N;i++)if(flags[f*N+i]===1)M.add(i);
 for(const[x,y,d,t,z]of certificate.trace){if(x===y||!M.has(x)||!M.has(y)||d!==rep[sub(x,y)]||T[d]!==t||add(z,add(x,y))!==t)throw Error('direct physical join does not replay');M.add(z);}
 const W=certificate.terminal;if(!W.every(x=>M.has(x)))throw Error('unproved membership');if(certificate.reason==='exterior'){if(W.length!==1||flags[f*N+W[0]]!==2)throw Error('exterior not established');}else if(certificate.reason==='capacity'){if(W.length!==28||new Set(W).size!==28)throw Error('invalid point count');}else throw Error('bad contradiction');return certificate.trace.length;}
function localLineFlags(g,base,hosts,extra){
 const {N,F,add,sub,opp}=g,T=g.D.slice();for(const H of hosts)for(const[d,t] of H){if(T[d]>=0&&T[d]!==t)throw Error('Signed conflict');T[d]=T[opp[d]]=t;}
 const available=[];for(let d=1;d<N;d++)if(T[d]>=0)available.push(d);
 const flags=base.slice(),par=new Uint16Array(N),value=new Uint8Array(N);for(const [f,pts]of extra)for(const p of pts){if(flags[f*N+p]===2)throw Error('Known exterior');flags[f*N+p]=1;}
 let edges=0,added=0,merges=0;for(let f=0;f<F;f++){const b=f*N;for(let x=0;x<N;x++)par[x]=x;value.fill(0);
  const root=a=>{while(par[a]!==a){par[a]=par[par[a]];a=par[a];}return a;};
  for(let x=0;x<N;x++)if(flags[b+x]===1)for(const d of available){const y=add(x,d),z=sub(T[d],add(x,y));if(y>=z)continue;edges++;let a=root(y),c=root(z);if(a!==c){if(a>c)[a,c]=[c,a];par[c]=a;merges++;}}
  for(let x=0;x<N;x++)value[root(x)]|=flags[b+x];
  for(let x=0;x<N;x++){const v=value[root(x)];if(v===3)throw Error('Direct fixed point and a class disagree; extract this separate contradiction');if(v===1&&flags[b+x]!==1)throw Error('Signed joins had not stabilized');if(v===2&&!flags[b+x]){flags[b+x]=2;added++;}}
 }return {flags,edges,merges,added};
}
function extendPhysical(g,base,hosts,ops) {
  const raw=ops.direct(g,base,hosts);
  if(raw.status==='excluded')return {certificate:{status:'join_contradiction',checked:ops.audit(g,base,hosts,raw),proof:raw}};
  const local=ops.local(g,base,hosts,raw.strengthened);
  return {flags:local.flags,certificate:{status:'bounded',positive:raw.additional,exterior:local.added,
    edges:local.edges,merges:local.merges,physical_hash:ops.digest(local.flags)}};
}
function verifyTwoHostPencil({add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts,witness}) {
  const N=2187,need=(v,why)=>{if(!v)throw Error(why);};
  const T=Int16Array.from(native),H=[];
  for(const h of [primary,secondary,...additionalHosts]){
    const points=new Set([0]);for(const[d,t]of h){need(T[d]<0||T[d]===t,'signed vector compatibility');T[d]=T[opp[d]]=t;points.add(d);points.add(opp[d]);}need(points.size===27,'27-point vector plane');H.push(points);
  }
  for(const[d,t]of extra){need(T[d]<0||T[d]===t,'known scalar compatibility');T[d]=T[opp[d]]=t;}
  const [d,t]=witness.pencil,L=witness.line;
  need(T[d]===t && L.length===3 && L[0]===0 && L[1]===d && L[2]===sub(t,d) && new Set(L).size===3,'actual common line');
  const owner=new Map(); const group=x=>owner.get(x)||new Set([x]);
  for(const row of witness.events){
    const [x,y,rule,...data]=row;need(!L.includes(x)&&!L.includes(y)&&x!==y,'distinct off-line endpoints');
    if(rule===0){
      const [l]=data;need(L.includes(l)&&T[rep[sub(l,x)]]===add(l,add(x,y)),'third on line through a pencil point');
    }else if(rule===1){
      const [f,s,l,m]=data;need(l!==m&&L.includes(l)&&L.includes(m),'shared two points of common line');
      for(const z of [x,y,l,m])need(flags[f*N+sub(z,s)]===1,'translated compulsory fragment incidence');
    }else if(rule===2){
      const h=H[data[0]];need(h && [...L,x,y].every(z=>h.has(z)),'pair and entire pencil line lie in the required vector plane');
    }else if(rule===3){
      const [z]=data;need(x!==z&&!L.includes(z)&&group(x).has(z),'old off-line component justified');
      need(T[rep[sub(x,z)]]===add(x,add(y,z)),'third of a determined internal join');
    }else throw Error('unknown rule');
    const a=group(x),b=group(y);need(!a.has(y),'nonredundant witness');
    for(const u of b)a.add(u);for(const u of a)owner.set(u,a);
  }
  const proved=[...group(witness.points[0])].sort((a,b)=>a-b);
  need(JSON.stringify(proved)===JSON.stringify(witness.points)&&proved.length>=25,'component exceeds capacity 27 minus 3');
  return witness.events.length;
}
function verifyMarkedLeaf(env,record){
 const {G,bare,positives,primary,secondary,baseDefects,p1Outside,negative}=env,{N,add,sub,opp,rep}=G;
 const membership=positives.map(xs=>new Set(xs)),T=baseDefects.slice(),hosts=[new Map(primary),new Map(secondary)];
 const need=(v,s)=>{if(!v)throw Error(s);},point=x=>Number.isInteger(x)&&x>=0&&x<N,plane=f=>Number.isInteger(f)&&f>=0&&f<membership.length;
 const inside=(f,x)=>plane(f)&&point(x)&&membership[f].has(x);
 const out=(f,x)=>plane(f)&&point(x)&&(bare[f*N+x]===2||f===2&&p1Outside.has(x));
 function set(d,t){need((T[d]<0||T[d]===t)&&point(d)&&point(t),'inconsistent added long orbit');T[d]=T[opp[d]]=t;}
 for(const h of [primary,secondary])for(const [d,t] of h)set(d,t);
 let terminal=false,joins=0,inferences=0;
 for(const row of record.trace){
  need(!terminal,'unexpected operation after contradiction');const [kind,...q]=row;
  if(kind==='join'){const [f,x,y,z]=q,d=rep[sub(x,y)];need(x!==y&&inside(f,x)&&inside(f,y)&&T[d]>=0&&z===sub(T[d],add(x,y)),'unverified signed join');membership[f].add(z);joins++;continue;}
  if(kind==='outside'){need(inside(q[0],q[1])&&out(q[0],q[1]),'point not both in and out');terminal=true;continue;}
  if(kind==='capacity'){const [f,list]=q;need(list.length>=28&&new Set(list).size>=28&&list.every(x=>inside(f,x)),'no 28-point plane');terminal=true;continue;}
  const [a,b,w,side,u,common]=q;need(plane(a)&&plane(b)&&point(w)&&(side===0||side===1),'bad plane translate');
  need(side===0?inside(a,u)&&out(b,add(u,w)):inside(b,u)&&out(a,sub(u,w)),'distinctness witness invalid');
  need(new Set(common).size===common.length&&common.every(x=>inside(a,x)&&inside(b,add(x,w))),'bad intersection points');
  if(kind==='cross_four'){need(common.length>=4,'small intersection');terminal=true;continue;}
  need(common.length===3,'expected three-point line');const [x,y,z]=common,t=add(add(x,y),z),axes=[...new Set([rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)]])].sort((a,b)=>a-b);
  const [A,B,C,D,E,F]=q.slice(6);
  if(kind==='cross_line'){need(B===t&&JSON.stringify(A)===JSON.stringify(axes),'wrong forced signed orbit');for(const d of axes)set(d,t);inferences++;continue;}
  if(kind==='cross_fixed'){need(axes.includes(A)&&B===t&&T[A]>=0&&T[A]!==t,'fixed signed cell not contradictory');}
  else if(kind==='cross_negative'){const j=N*A+t;need(axes.includes(A)&&B===t&&Boolean(negative[j>>3]>>(j&7)&1),'missing negative signed cell');}
  else if(kind==='cross_fixed_host'){need((A===0||A===1)&&t!==0&&[...axes,rep[t]].includes(B)&&hosts[A].has(B)&&C===axes[0]&&D===t&&hosts[A].get(C)!==t,'no fixed-host obstruction');}
  else if(kind==='cross_physical'){need(axes.includes(A)&&B===t&&inside(C,D)&&inside(C,E)&&D!==E&&rep[sub(D,E)]===A&&F===sub(t,add(D,E))&&out(C,F),'invalid signed third vs exterior');}
  else throw Error('unknown physical trace operation '+kind);
  terminal=true;
 }
 need(terminal,'missing contradiction');
 return {joins,extra_inferred_lines:inferences,terminal:record.trace.at(-1)[0]};
}
const ops={direct:directPhysical,audit:auditDirect,local:localLineFlags,digest};

const readArchive=read(packetPath), asList=readArchive.originals ?? [readArchive];
const boundRaw=readFileSync(join(study,'positive-after-216/verified-390.json'));
assert.equal(hash(boundRaw),'ed079f51558549020e846f3b3e4e945a31374fd49c3a6a76511c7fd8d632660c');
const exposed=JSON.parse(boundRaw).unresolved;
const cases=read(join(study,'../../primary-1664-native-35.json')).cases;
const lookup=new Map(bank.map(m=>[m.support+':'+m.id,m]));
const model=(s,n)=>{const m=lookup.get(s+':'+n);assert(m);return m;};
const absolute=read(resolve(study,'../../../../template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638190.json'));
const negative=inflateSync(Buffer.from(absolute.bitmask_zlib_base64,'base64'));assert.equal(hash(negative),'2aaa9ad4d98fee222f6250fb2b511d83cf2ce206d494dc3f223b0121503cebd8');
// The two signed contradictions below original 151 are already present in the
// older common D(1297)=33 ledger, before the two primary tables were separated.
const commonRecord=read(join(study,'snapshot-1468653-common.json'));
assert.equal(commonRecord.sha256,'b6fa499dbdecc2ff435de69845001cffdfd1d5162adff35afd5c82a8ced21eff');
const packed=Buffer.from(commonRecord.packed_base64,'base64'),common=new Uint8Array(commonRecord.raw_bytes);
assert.equal(hash(packed),commonRecord.packed_sha256);
let ix=0,at=0;
while(ix<packed.length){const control=packed[ix++],len=(control&127)+1;assert(at+len<=common.length);
 if(control&128){assert(ix<packed.length);common.fill(packed[ix++],at,at+len);}
 else{assert(ix+len<=packed.length);common.set(packed.subarray(ix,ix+len),at);ix+=len;}
 at+=len;
}
assert.equal(at,597872);assert.equal(hash(common),commonRecord.sha256);
for(const [d,t] of [[126,1572],[268,1360]]){const n=2187*d+t;assert(common[n>>3]&(1<<(n&7)));negative[n>>3]|=1<<(n&7);}
const sort=xs=>xs.slice().sort((a,b)=>a-b);
for(const readData of asList){
 const index=readData.original,root=read(join(study,'after-153/1664-'+String(index).padStart(3,'0')+'/root.json')),second=cases[index];
 assert.deepEqual(root.native,readData.native);assert.equal(root.original_case,index);assert.deepEqual(second.unconditioned_row,root.native);
 const base=extendPhysical(g,flags,[primary,second.cells],ops);assert.deepEqual(base.certificate,root.receipt.physical);
 const closePath=path=>{
    let child=base,hosts=[primary,second.cells];for(const [s,id]of path){hosts.push(model(s,id).cells);child=extendPhysical(g,child.flags,hosts,ops);assert(child.flags);}
    return {child,hosts};
 };
 const top=new Set(),keys=new Map(),stages=new Set();let checkedRows=0;
 for(const item of readData.selected_children){
  assert.equal(item.path.length,1);const [s,n]=item.path[0],m=model(s,n);assert.deepEqual(m.cells,item.child_cells);
  assert.equal(s,root.receipt.smallest_support);assert(root.receipt.smallest_options.includes(n));assert(!top.has(n));top.add(n);
  const {hosts,child}=closePath(item.path);assert.deepEqual(child.certificate,item.physical);
  const positives=Array.from({length:F},(_,f)=>{const a=[];for(let x=0;x<N;x++)if(child.flags[N*f+x]===1)a.push(x);return a;});
  const d=g.D.slice();for(const [a,t]of m.cells)d[a]=d[opp[a]]=t;
  assert.deepEqual(verifyMarkedLeaf({G:g,bare:child.flags,positives,primary,secondary:second.cells,baseDefects:d,p1Outside:new Set(),negative},item.trace),item.verified);
 }
 const all=[...(readData.physical_support_obstructions??[]),...(readData.remaining_child?[readData.remaining_child]:[]),...(readData.conditional_partition?[readData.conditional_partition]:[]),...(readData.child_support_obstructions??[]),...(readData.deeper_leaf_obstructions??[])].sort((a,b)=>a.path.length-b.path.length);
 for(const last of all){
 const pathKey=last.path.map(k=>k.join(':')).join('/');assert(!stages.has(pathKey));stages.add(pathKey);
 const [s0,id0]=last.path[0];assert.equal(s0,root.receipt.smallest_support);assert(root.receipt.smallest_options.includes(id0));
 if(last.path.length===1){assert(!top.has(id0));top.add(id0);}else{const parent=last.path.slice(0,-1).map(k=>k.join(':')).join('/'),[s,id]=last.path.at(-1),expected=keys.get(parent);assert(expected && expected.s===s && expected.ids.delete(id));}
 if(last.status==='excluded_intersection'||last.status==='excluded_join'){
   const prefix=closePath(last.path.slice(0,-1)),[support,rawId]=last.path.at(-1),table=model(support,rawId).cells;
   assert.deepEqual(table,last.table);assert.equal(prefix.child.certificate.physical_hash,last.parent_physical);
   const hosts=[...prefix.hosts,table],child=extendPhysical(g,prefix.child.flags,hosts,ops);
   assert.deepEqual(child.certificate,last.physical);
   if(last.status==='excluded_join'){assert(!child.flags);continue;}
   assert(child.flags);
   const positives=Array.from({length:F},(_,f)=>{const a=[];for(let x=0;x<N;x++)if(child.flags[N*f+x]===1)a.push(x);return a;});
   const defects=g.D.slice();for(const [d,t]of hosts.slice(2).flat())defects[d]=defects[opp[d]]=t;
   assert.deepEqual(verifyMarkedLeaf({G:g,bare:child.flags,positives,primary,secondary:second.cells,baseDefects:defects,p1Outside:new Set(),negative},last.trace),last.verified);
   continue;
 }
 const {hosts,child}=closePath(last.path),opened=[];assert.equal(child.certificate.physical_hash,last.physical_flags_sha256);
 const rowIds=last.rows.map(q=>q[0]);assert.deepEqual(rowIds.slice().sort((a,b)=>a-b),root.receipt.remaining_all_options[last.support].slice().sort((a,b)=>a-b));
assert.equal(new Set(rowIds).size,rowIds.length);const counts={};
for(const [id,w]of last.rows){
 const model30=model(last.support,id),H=model30.cells,M=new Map(H),[type,...v]=w;counts[type]=(counts[type]??0)+1;
 if(type==='short_cap'){const [a,b,c]=v,points=new Set([1,...[...hosts,H].flat().filter(q=>q[1]===0).map(q=>q[0])]);
 assert(a!==b&&a!==c&&b!==c&&[a,b,c].every(d=>points.has(d)));assert(rep[add(a,b)]===c||rep[sub(a,b)]===c);}
 else if(type==='physical_exterior'){const [d,t,f,x,y,z]=v;assert(x!==y&&M.get(d)===t&&rep[sub(x,y)]===d&&add(x,add(y,z))===t);assert.equal(child.flags[N*f+x],1);assert.equal(child.flags[N*f+y],1);assert.equal(child.flags[N*f+z],2);}
 else if(type==='conflicting_value'){const [h,d,expected,actual]=v;assert.equal(new Map(hosts[h]).get(d),expected);assert.equal(M.get(d),actual);assert.notEqual(expected,actual);}
 else if(type==='distinct_vector_planes'){const [h,points]=v,known=new Map(hosts[h]),common=[...known.keys()].filter(d=>M.has(d));assert.deepEqual(points,common);assert(common.length>0&&common.length<13&&(common.length>1||known.get(common[0])!==0));}
 else if(type==='nonvector_triple'){const [f,x,y,z,d,b,t]=v;for(const k of [x,y,z])assert.equal(child.flags[N*f+k],1);assert.equal(rep[sub(x,y)],d);assert.equal(rep[sub(x,z)],b);assert(M.has(b));assert.equal(M.get(d),t);assert.notEqual(add(x,add(y,z)),t);}
 else if(type==='open'){assert.equal(v.length,0);opened.push(id);}
 else if(type==='exterior_pencil'){const [n,witness]=v;assert.equal(verifyTwoHostPencil({...g,native:g.D,flags:child.flags,primary,secondary:hosts[1],additionalHosts:[...hosts.slice(2),H],extra:[],witness}),n);}
 else throw Error('Unverified terminal '+type);
}
assert.deepEqual(counts,last.rejection_types);

 checkedRows+=rowIds.length;if(opened.length)keys.set(pathKey,{s:last.support,ids:new Set(opened)});
 }
 for(const v of keys.values())assert.equal(v.ids.size,0);
 const required=exposed.filter(r=>r[0]===index).map(r=>{assert.equal(r[1],root.native[1]);assert.equal(r[2].length,1);return r[2][0][1];});
 const pending=readData.unclassified??[];for(const [s,id] of pending){assert.equal(s,root.receipt.smallest_support);assert(!top.has(id));top.add(id);}
 assert.deepEqual(sort([...top]),sort(required));
 console.log(JSON.stringify({primary:1664,original:index,marker:root.native,formerly_open:required.length,translated_children:readData.selected_children.length,exact_support_proofs:all.length,signed_models_examined:checkedRows,bounded_unclassified:pending.length}));
}
