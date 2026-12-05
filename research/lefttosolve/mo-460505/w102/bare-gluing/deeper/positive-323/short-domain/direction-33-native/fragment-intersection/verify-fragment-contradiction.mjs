import {readFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';

export function verifyMarkedLeaf(env,record){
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

export function prepareMarkedEvidence(k) {
 const get=s=>JSON.parse(readFileSync(new URL(s,import.meta.url)));
 const sha=a=>createHash('sha256').update(a).digest('hex');
 const G=(function(){const N=2187,T=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);for(let a=0;a<N;a++)for(let b=0;b<N;b++)T[a*N+b]=(a+b)%3+3*T[(a/3|0)*N+(b/3|0)];const add=(a,b)=>T[N*a+b];for(let i=0;i<N;i++){opp[i]=add(i,i);rep[i]=Math.min(i,opp[i]);}const sub=(a,b)=>add(a,opp[b]);return{N,add,sub,opp,rep};})(),N=G.N,F=3481,bare=new Uint8Array(N*F);
 for(const i of [0,1150,2300,3450]){
   const shard=get('../../bare-physical-flags-'+i+'.json');
   const raw=inflateSync(Buffer.from(shard.flags_zlib_base64,'base64'));
   if(shard.plane_start!==i||sha(raw)!==shard.sha256)throw Error('Physical flag shard');
   bare.set(raw,i*N);
 }
 if(sha(bare)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('Bare physical flag checksum');
 const positives=Array.from({length:F},(_,f)=>{const out=[];for(let i=0;i<N;i++)if(bare[f*N+i]===1)out.push(i);return out;});
 const overlay=get('../../../nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json');
 for(const i of overlay.new_exterior_indices){if(bare[i]===1)throw Error('Inconsistent unconditional exterior');bare[i]=2;}
 const q=get('../fixed-host-quotient.json'),cat=q.catalogue,baseDefects=new Int16Array(N).fill(-1);
 baseDefects[1]=baseDefects[2]=0;
 for(const tri of cat.specification){
   const X=tri.map((v,j)=>3*cat.rows[v].reduce((a,b)=>3*a+b,0)+(cat.phases[v]+Number(j===2))%3);
   const t=G.add(X[0],G.add(X[1],X[2]));for(const x of X)for(const y of X)if(x!==y)baseDefects[G.sub(x,y)]=t;
 }
 const packed=get('../all-native-conditional-mask.json'),bytes=Buffer.from(packed.packed_base64,'base64');
 if(sha(bytes)!==packed.pack_bytes_sha256)throw Error('Packed conditional mask');
 const negative=new Uint8Array(597872);let u=0,v=0;
 while(u<bytes.length){const t=bytes[u++],n=(t&127)+1;if(v+n>negative.length)throw Error('Invalid encoded length');if(t>=128){if(u>=bytes.length)throw Error('Missing run byte');negative.fill(bytes[u++],v,v+n);}else{if(u+n>bytes.length)throw Error('Missing literal');negative.set(bytes.subarray(u,u+n),v);u+=n;}v+=n;}
 if(v!==negative.length||sha(negative)!=='fd6c5e215a1a51e6e13378ccde44f0c7161df830742d1c7dbf95207ad4d6802e')throw Error('Signed projection hash');
 const p1=get('../p1-conditional-consequences.json').primary_models.find(m=>m.template===k);
 if(!p1)throw Error('Unknown primary template');
 return {G,bare,positives,primary:q.primary_tables[k===1660?0:1],baseDefects,p1Outside:new Set(p1.additional_canonical_P1_exteriors),negative,
   cases:get('../primary-'+k+'-native-35.json').cases};
}

export function verifyRecord(E,rec){
 if(rec.specimen!==323||String(rec.condition)!=='1297,33'||rec.native_axis!==35||rec.native_total!==112||rec.proof.status!=='excluded')throw Error('Unexpected claimed conditional root');
 const root=E.cases[rec.native_index];if(!root||root.outcome!=='retained'||JSON.stringify(root.cells)!==JSON.stringify(rec.secondary_table))throw Error('Incorrect native-35 physical host');
 const result=verifyMarkedLeaf({...E,secondary:root.cells},rec.proof);
 if(JSON.stringify(result)!==JSON.stringify(rec.physical_replay))throw Error('Wrong physical operation counts');
 return result;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const ready=new Map();
 for(const file of process.argv.slice(2)){const rec=JSON.parse(readFileSync(file));if(!ready.has(rec.primary_template))ready.set(rec.primary_template,prepareMarkedEvidence(rec.primary_template));console.log(JSON.stringify({primary:rec.primary_template,index:rec.native_index,...verifyRecord(ready.get(rec.primary_template),rec)}));}
}
