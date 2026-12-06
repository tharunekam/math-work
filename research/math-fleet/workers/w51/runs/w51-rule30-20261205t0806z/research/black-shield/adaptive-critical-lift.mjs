import {readFile} from "node:fs/promises";

async function compactCritical(hex,spec,delay){
 const n=1048576,mask=n-1,max=536870911,term=46,N=10134;let raw=BigInt(hex);
 const bit=new Uint8Array(N),l=new Uint16Array(N),r=new Uint16Array(N);for(let i=term;i<N;i++){const record=Number(raw&8589934591n);bit[i]=record%32;l[i]=Math.floor(record/32)%16384;r[i]=Math.floor(record/524288)%16384;raw>>=33n;}if(raw)throw Error("trailing record");
 function score(word){let i=N-1;while(i>=term)i=(word>>>bit[i])&1?r[i]:l[i];return i;}
 const split=spec.map(v=>new Set(v.states)),extra=new Map(),extraWord=[],extraWidth=[],init=new Uint8Array(n);for(const v of split[0])init[v]=1;
 function insert(word,width){if(split[width-20].has(word)){insert(word,width+1);insert(word+2**width,width+1);}else{const id=n+extraWord.length;extra.set(2**width+word,id);extraWord.push(word);extraWidth.push(width);}}
 for(const x of split[0])insert(x,20);
 const all=n+extraWord.length,V=new Uint8Array(all),lo=new Uint8Array(n),hi=new Uint8Array(n),prof=[];lo.fill(255);
 for(let d=5;d<=9;d++)prof[d]=[new Uint32Array(2**(18-d)),new Uint32Array(2**(18-d))];
 const word=id=>id<n?id:extraWord[id-n],width=id=>id<n?20:extraWidth[id-n];
 for(let id=0;id<all;id++){if(id<n&&init[id])continue;const p=word(id),s=score(p),k=p&mask;V[id]=s;lo[k]=Math.min(lo[k],s);hi[k]=Math.max(hi[k],s);for(let d=5;d<=9;d++)prof[d][s>>>5][p&(prof[d][0].length-1)]|=1<<(s&31);}
 function reset(x,d){let a=x>>>0,b=Math.floor(x/4294967296);for(let i=0;i<d;i++){const z=(((a<<1)|1)^(a|(a>>>1)|(b<<31)))>>>0;b=(((b<<1)|(a>>>31))^(b|(b>>>1)))>>>0;a=z;}return ((a>>>2)|(b<<30))&max;}
 function resolve(x,w){const p=x&mask;if(!init[p])return p;for(let k=21;k<=w;k++){const y=x&(2**k-1),id=extra.get(2**k+y);if(id!==undefined)return id;}return -1;}
 const index=new Int32Array(all),ids=new Int32Array(all);index.fill(-1);let M=0;
 for(let id=0;id<all;id++){if(id<n&&init[id])continue;const p=word(id),d=delay[p%128],goal=93+V[id]-11*d;if(d<5||goal<0||goal>45)continue;const k=reset(p,d)&(prof[d][0].length-1);if(!((prof[d][goal>>>5][k]>>>(goal&31))&1))continue;index[id]=M;ids[M++]=id;}
 const off=new Uint32Array(M+1),indeg=new Uint32Array(M),chunks=[];let pag=new Uint32Array(65536),at=0,edgeLen=0,probes=0,extension=0;
 function add(y){pag[at++]=y;if(at===65536){chunks.push(pag);pag=new Uint32Array(65536);at=0;}edgeLen++;indeg[y]++;}
 for(let i=0;i<M;i++){const id=ids[i],p=word(id),w=width(id),d=delay[p%128],goal=93+V[id]-11*d,neighbors=new Set();
  for(let tail=0;tail<2**(d+2);tail++){const x=p+tail*2**w,y=reset(x,d),base=y&mask;probes++;
   if(goal<lo[base]||goal>hi[base])continue;const j=resolve(y,w);if(j>=0){if(index[j]>=0&&V[j]===goal)neighbors.add(index[j]);continue;}
   const jump=2**(w+d+2),limit=2**(29-w);for(let h=0;h<limit;h++){const target=resolve(reset(x+h*jump,d),29);if(target<0)throw Error("unresolved");if(index[target]>=0&&V[target]===goal)neighbors.add(index[target]);extension++;}
  }
  for(const j of neighbors)add(j);off[i+1]=edgeLen;if((i&2047)===2047)await new Promise(r=>setTimeout(r,0));
 }
 const edges=new Uint32Array(edgeLen);chunks.forEach((q,i)=>edges.set(q,i*65536));edges.set(pag.subarray(0,at),chunks.length*65536);
 const ro=new Uint32Array(M+1);for(let i=0;i<M;i++)ro[i+1]=ro[i]+indeg[i];const rc=ro.slice(),back=new Uint32Array(edgeLen);for(let i=0;i<M;i++)for(let j=off[i];j<off[i+1];j++)back[rc[edges[j]]++]=i;
 const seen=new Uint8Array(M),stack=new Uint32Array(M),cursor=new Uint32Array(M),order=new Uint32Array(M);let ord=0;
 for(let i=0;i<M;i++)if(!seen[i]){let depth=1;stack[0]=i;cursor[0]=off[i];seen[i]=1;while(depth){const k=depth-1,u=stack[k];if(cursor[k]===off[u+1]){order[ord++]=u;depth--;continue;}const v=edges[cursor[k]++];if(!seen[v]){seen[v]=1;stack[depth]=v;cursor[depth]=off[v];depth++;}}}
 const groups=new Int32Array(M);groups.fill(-1);let count=0;const cyclic=[];const code=id=>2**width(id)+word(id);
 for(let j=ord-1;j>=0;j--){const n=order[j];if(groups[n]>=0)continue;let top=1;stack[0]=n;groups[n]=count;const members=[];
   while(top){const u=stack[--top];members.push(u);for(let a=ro[u];a<ro[u+1];a++){const v=back[a];if(groups[v]<0){groups[v]=count;stack[top++]=v;}}}
   const links=[];for(const u of members)for(let i=off[u];i<off[u+1];i++)if(groups[edges[i]]===count)links.push([code(ids[u]),code(ids[edges[i]])]);if(links.length)cyclic.push({states:members.length,edges:links.length,links});count++;
 }
 return{states:M,edges:edgeLen,probes,expanded:extension,components:count,cyclic};
}

async function mixedLift(component,delay,limit){
 const basic=component.links.map(([x,y])=>{const a=Math.floor(Math.log2(x)),b=Math.floor(Math.log2(y)),p=x-2**a,q=y-2**b,d=delay[p%128];return{a,b,p,q,d,n:Math.max(a,b+d+2)};});
 function read(x,d,width){let l=x>>>0,h=Math.floor(x/4294967296);for(let k=0;k<d;k++){const z=(((l<<1)|1)^(l|(l>>>1)|(h<<31)))>>>0;h=(((h<<1)|(l>>>31))^(h|(h>>>1)))>>>0;l=z;}if(width<=30)return (l>>>2)%2**width;return((l>>>2)+(h%2**(width-30))*1073741824);}
 let first=0,slots=[],steps=[];
 for(let e=0;e<basic.length;e++){const z=basic[e],stride=2**z.a;for(let t=0;t<2**(z.n-z.a);t++){const x=z.p+t*stride;first++;if(read(x,z.d,z.b)===z.q)slots.push([e,x]);}}
 let expansions=first;
 for(let extra=0;extra<=limit;extra++){
   if(slots.length>900000)return{first,steps,exhausted:false};
   const edges=new Map(),rev=new Map(),keys=new Set(),source=new Float64Array(slots.length),target=new Float64Array(slots.length);
   for(let i=0;i<slots.length;i++){const [j,x]=slots[i],z=basic[j],w=z.a+extra,v=z.b+extra,from=2**w+x%2**w,to=2**v+read(x,z.d,v);source[i]=from;target[i]=to;
    if(!edges.has(from))edges.set(from,new Set());if(!rev.has(to))rev.set(to,new Set());edges.get(from).add(to);rev.get(to).add(from);keys.add(from);keys.add(to);}
   const seen=new Set(),order=[];
   for(const a of keys)if(!seen.has(a)){const st=[a];while(st.length){let u=st.pop();if(u<0){order.push(-u);continue;}if(seen.has(u))continue;seen.add(u);st.push(-u);for(const v of edges.get(u)||[])if(!seen.has(v))st.push(v);}}
   const labels=new Map(),groups=[];for(let i=order.length-1;i>=0;i--){const start=order[i];if(labels.has(start))continue;const id=groups.length,bag=[start],g=[];labels.set(start,id);while(bag.length){const u=bag.pop();g.push(u);for(const v of rev.get(u)||[])if(!labels.has(v)){labels.set(v,id);bag.push(v);}}groups.push(g);}
   const active=new Set(),loops=[];for(let j=0;j<groups.length;j++){const g=groups[j];if(g.length<2&&!edges.get(g[0])?.has(g[0]))continue;active.add(j);let links=0;for(const u of g)for(const v of edges.get(u)||[])if(labels.get(v)===j)links++;loops.push({vertices:g.length,links});}
   const keep=[];for(let i=0;i<slots.length;i++){const a=labels.get(source[i]),b=labels.get(target[i]);if(a===b&&active.has(a))keep.push(slots[i]);}
   const links=[...edges].flatMap(([a,vs])=>[...vs].map(b=>[a,b]));steps.push({extra,expansions,retained:keep.length,vertices:keys.size,edge_count:links.length,groups,links,cyclic:loops});
   if(!keep.length)return{first,steps,exhausted:true};slots=[];for(const [j,x]of keep){slots.push([j,x],[j,x+2**(basic[j].n+extra)]);}expansions=slots.length;await new Promise(r=>setTimeout(r,0));
 }
 return{first,steps,exhausted:false};
}

const [scorePath,priorPath,delayPath]=process.argv.slice(2);
if(!scorePath||!priorPath||!delayPath)throw Error("Supply W51AdaptivePairPotential.lean, strict-pair-29.json and W51BlackPairDelay.lean");
const hex=(await readFile(scorePath,"utf8")).match(/private def nodes : Nat := (0x[0-9a-f]+)/)[1];
const previous=JSON.parse(await readFile(priorPath,"utf8"));
const specs=previous.refinements.map(z=>{const edges=new Set(z.edges.map(x=>x.join(",")));return{width:z.w,states:z.groups.filter(g=>g.length>1||edges.has(g[0]+","+g[0])).flat().map(Number).sort((a,b)=>a-b)};});
const raw=BigInt((await readFile(delayPath,"utf8")).match(/private def table : Nat := (\d+)/)[1]),delay=Array.from({length:128},(_,i)=>Number(raw>>BigInt(4*i)&15n));
const graph=await compactCritical(hex,specs,delay);
if(graph.cyclic.length!==1||graph.cyclic[0].states!==37)throw Error("critical component changed");
const lifted=await mixedLift(graph.cyclic[0],delay,1);
if(!lifted.exhausted||lifted.steps.length!==2||lifted.steps[1].edge_count!==116)throw Error("single-bit acyclicity failed");
console.log(JSON.stringify({coefficient:[93,11],graph,lifted,maximum_extended_width:29,kernel_verified:false,root_proved:false},null,2));
