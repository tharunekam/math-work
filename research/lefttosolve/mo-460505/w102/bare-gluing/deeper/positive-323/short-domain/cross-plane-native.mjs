// Discover and trim conditional cross-plane native-join proofs on sample 323.
// Run verify-cross-plane-native.py --prepare before invoking this file.
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { createHash } from 'node:crypto';
const [prepared,run,output]=process.argv.slice(2);
if(!output)throw Error('Usage: node cross-plane-native.mjs prepared-dir run-dir report.json');
function read(path,expected){const bytes=readFileSync(path),digest=createHash('sha256').update(bytes).digest('hex');if(digest!==expected)throw Error('Unexpected input '+path+' '+digest);return bytes;}
const N=2187,geometry=readFileSync(join(prepared,'geometry.bin')),D=Int16Array.from({length:N},(_,i)=>geometry.readInt16LE(i*2)),inputNonshort=[];
for(let i=1;i<N;i++)if(geometry[2*N+i])inputNonshort.push(i);
const raw=read(join(prepared,'after-labels.bin'),'00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'),K=new Uint32Array(raw.length/4);for(let i=0;i<K.length;i++)K[i]=raw.readUInt32LE(4*i);
const st=read(join(run,'prior-flags.bin'),'496d99f5418d5403a422295584c8b8164442f50ecee5d7070c63a1d316b7aac2'),mask=read(join(run,'signed.bin'),'b99a706464f5ed7eb880f2e1e2bca9b4fd28338b21210d8652f00d1c56c553b7');
const A=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N);for(let x=0;x<N;x++)for(let y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3|0)+(y/3|0)];
const add=(x,y)=>A[N*x+y];for(let x=0;x<N;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}const sub=(x,y)=>add(x,opp[y]);const g={N,pts:{length:3481},K,st,D,add,sub,rep,opp,mask,inputNonshort};
const search=function(g,start,end){
 const {N,pts,K,st,D,add,sub,rep,opp,mask}=g,V=K.length,ns=new Uint8Array(N);
 for(const d of [...g.inputNonshort])ns[d]=1;
 for(let d=1;d<N;d++){const j=N*d;if(mask[j>>3]>>(j&7)&1)ns[d]=1;if(D[d]>0)ns[rep[d]]=ns[rep[D[d]]]=1;}
 const head=new Int32Array(V).fill(-1),next=new Int32Array(V),seeds=new Set(),known=Array.from({length:pts.length},()=>[]);
 for(let f=0;f<pts.length;f++){if(f===2)continue;const row=f*N;for(let x=0;x<N;x++){const i=row+x,c=K[i];if(st[c]===1){known[f].push(x);continue;}if(st[c])continue;
 if(c>=start&&c<end&&!seeds.has(c))for(let j=head[c];j>=row;j=next[j]){const y=j-row,t=D[sub(x,y)];if(t<0)continue;const q=K[row+sub(t,add(x,y))];if(q!==c&&st[q]!==1){seeds.add(c);break;}}
 next[i]=head[c];head[c]=i;}}
 const ans=[],n=Array.from(seeds).sort((a,b)=>a-b);let tested=0,inferred=0,bounded=0,maximum=0;
 for(const c of n){if(st[c])continue;tested++;const queue=[c],assumed=new Set(queue),planes=new Map(),proof=[];let witness=null,kind=0;
 for(let at=0;at<queue.length&&!witness;at++){if(queue.length>10000){bounded++;break;}const d=queue[at];
 for(let i=head[d];i>=0&&!witness;i=next[i]){const f=i/N|0,z=i%N,row=f*N;if(!planes.has(f))planes.set(f,new Set(known[f]));const P=planes.get(f);if(P.has(z))continue;
 for(const x of P){const dir=sub(x,z),t=D[dir];if(t>=0){const y=sub(t,add(x,z)),q=K[row+y];if(st[q]===2){kind=1;witness=[f,x,z,y];break;}if(!st[q]&&!assumed.has(q)){assumed.add(q);queue.push(q);proof.push(f,x,z,y);}}
 if(ns[rep[dir]]){const y=opp[add(x,z)];if(P.has(y)){kind=2;witness=[f,x,z,y];break;}}}
 P.add(z);if(P.size>=28&&!witness){kind=3;witness=[f,...P];}}}
 inferred+=proof.length/4;maximum=Math.max(maximum,queue.length);
 if(witness){st[c]=2;ans.push([c,kind,proof.length/4,...proof,...witness]);}}
 return {queries:tested,implications:inferred,bounded,maximum,events:ans};};
const trim=function(g,events){const {N,K,st}=g,res=[];for(const row of events){const[c,kind,n,...rest]=row,pr=rest.slice(0,4*n),w=rest.slice(4*n),q=(f,x)=>K[N*f+x],needed=new Set();const f=w[0];for(const x of(kind===1?w.slice(1,3):w.slice(1)))needed.add(q(f,x));const keep=[];for(let i=n-1;i>=0;i--){const [f,x,y,z]=pr.slice(4*i,4*i+4);if(needed.delete(q(f,z))){keep.push([f,x,y,z]);needed.add(q(f,x));needed.add(q(f,y));}}for(const k of needed)if(k!==c&&st[k]!==1)throw Error('unproved '+k);keep.reverse();res.push([c,kind,keep.length,...keep.flat(),...w]);}return res;};
const result=search(g,0,K.length),proof=trim(g,result.events),next=search(g,0,K.length);writeFileSync(output,JSON.stringify({queries:result.queries,implications:result.implications,maximum:result.maximum,bounded:result.bounded,secondPass:next.queries,extra:next.events.length,native_implication_obstructions:proof})+'\n');
console.log(JSON.stringify({queries:result.queries,rejected:proof.length,implications:result.implications,second_pass_new:next.events.length}));
