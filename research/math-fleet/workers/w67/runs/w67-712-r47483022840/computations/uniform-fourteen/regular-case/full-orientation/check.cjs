function constrainedCovers(ms,n,k,cap,onResult){
 const masks=[],covers=[],members=[],target=[],full=(1n<<BigInt(ms.length))-1n;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const t=(1<<a)|(1<<b)|(1<<c);let m=0n;
   for(let i=0;i<ms.length;i++)if((ms[i]&t)===t)m|=1n<<BigInt(i);
   if(m){masks.push(t);covers.push(m);members.push([a,b,c]);}}
 for(let i=0;i<ms.length;i++){const bit=1n<<BigInt(i);target.push(covers.map((m,j)=>m&bit?j:-1).filter(j=>j>=0));}
 const pairShare=target.map(row=>row.reduce((m,c)=>m|covers[c],0n));
 const used=new Uint8Array(n),blocked=new Uint8Array(masks.length),chosen=[];let nodes=0,solutions=0;
 const blockedByDegree=c=>members[c].some(i=>used[i]>=cap);
 function rec(rest,left){nodes++;if(!rest){if(left!==0)throw Error("shorter cover");solutions++;onResult?.(chosen.map(i=>masks[i]));return;}
   if(!left)return;let row=null,count=1e9,remaining=rest,packing=0;
   for(let i=0;i<ms.length;i++)if(rest>>BigInt(i)&1n){
     if(remaining>>BigInt(i)&1n){packing++;remaining&=~pairShare[i];if(packing>left)return;}
     const options=target[i].filter(c=>!blocked[c]&&!blockedByDegree(c));
     if(!options.length)return;if(options.length<count){count=options.length;row=options;}
   }
   const off=[];for(const c of row){const next=rest&~covers[c];if(left>1||!next){
       chosen.push(c);for(const x of members[c])used[x]++;rec(next,left-1);
       for(const x of members[c])used[x]--;chosen.pop();}
     blocked[c]=1;off.push(c);}
   for(const c of off)blocked[c]=0;
 }
 rec(full,k);return {nodes,solutions};
}
function automorphisms(g){
 const n=g.length,all=(1<<n)-1,map=Array(n).fill(-1),out=[],pc=new Uint8Array(all+1);for(let i=1;i<=all;i++)pc[i]=pc[i>>1]+(i&1);
 function rec(used,k){if(k===n){out.push(map.slice());return;}
 let best=-1,candidates=0,mn=n+1;for(let a=0;a<n;a++)if(map[a]<0){
   let s=all&~used;for(let i=0;i<n&&s;i++)if(map[i]>=0)s&=(g[a]>>i&1)?g[map[i]]:(all^g[map[i]]);
   if(!s)return;if(pc[s]<mn){mn=pc[s];best=a;candidates=s;}}
 for(let m=candidates;m;m&=m-1){const b=31-Math.clz32(m&-m);map[best]=b;rec(used|1<<b,k+1);map[best]=-1;}
 }rec(0,0);return out;
}
function reduce(g,rows){
 const perms=automorphisms(g),seen=new Set(),representatives=[];const masks=[...new Set(rows.flat())],trans=perms.map(p=>{
   const table=new Uint16Array(1<<g.length);for(const m of masks){let z=0;for(let s=m;s;s&=s-1)z|=1<<p[31-Math.clz32(s&-s)];table[m]=z;}return table;
 });
 for(const row of rows){const key=row.join(',');if(seen.has(key))continue;representatives.push(row);
   for(const t of trans)seen.add(row.map(m=>t[m]).sort((a,b)=>a-b).join(','));}
 if(seen.size!==rows.length)throw Error('orbit inventory not closed');
 return {automorphisms:perms.length,representatives};
}
function orientationCore(g){
 const n=g.length,edge=Array.from({length:n},()=>Array(n).fill(0)),ends=[null];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!(g[i]>>j&1)){const x=ends.length;ends.push([i,j]);edge[i][j]=x;edge[j][i]=-x;}
 const constraints=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
   const vertices=[a,b,c,d],Q=(1<<a)|(1<<b)|(1<<c)|(1<<d),es=[];for(const i of vertices)for(const j of vertices)if(i<j&&edge[i][j])es.push(edge[i][j]);
   if(es.length>4)continue;let good=[];
   for(let v=0;v<(1<<es.length);v++){const deg=Array(n).fill(0);es.forEach((e,k)=>deg[ends[e][v>>k&1?0:1]]++);
    if(vertices.some(i=>deg[i]>=2))good.push(v);}
   let bad=[];for(let used=0;used<1<<es.length;used++){for(let value=used;;value=(value-1)&used){
     if(!good.some(v=>(v&used)===value)&&!bad.some(([s,x])=>(s&used)===s&&(value&s)===x))bad.push([used,value]);
     if(!value)break;}}
   const clauses=bad.map(([s,x])=>es.flatMap((e,k)=>s>>k&1?[x>>k&1?-e:e]:[]));if(clauses.length)constraints.push({Q,clauses});
 }
 return {n,edge,ends,constraints};
}
function testOrientation(core,exceptional,limit=Infinity){
 const {n,edge,ends,constraints}=core,cls=[];for(const x of constraints)if(!exceptional.some(t=>(x.Q&t)===t))cls.push(...x.clauses);
 for(const t of exceptional){const vs=[];for(let v=0;v<n;v++)if(t>>v&1)vs.push(v);for(const a of vs){const b=vs.filter(x=>x!==a);if(edge[a][b[0]]&&edge[a][b[1]])cls.push([-edge[a][b[0]],-edge[a][b[1]]]);}}
 const val=new Int8Array(ends.length),rows=edge.map(z=>z.filter(Boolean)),trail=[];let nodes=0;
 function add(lit){const v=Math.abs(lit),s=lit>0?1:-1;if(val[v])return val[v]===s?0:-1;val[v]=s;trail.push(v);return 1;}
 function clear(k){while(trail.length>k)val[trail.pop()]=0;}
 function solve(){
   if(++nodes>limit)return -1;let change=true,best=0;
   while(change){change=false;let shortest=100;
     for(const cl of cls){let undef=0,first=0,met=false;
       for(const l of cl){const p=l>0?val[l]:-val[-l];if(p>0){met=true;break;}if(!p){undef++;if(!first)first=l;}}
       if(met)continue;if(!undef)return 0;if(undef===1){add(first);change=true;}
       else if(undef<shortest){shortest=undef;best=first;}}
     for(const row of rows){let yes=0,unknown=0;for(const l of row){const p=l>0?val[l]:-val[-l];if(p>0)yes++;if(!p)unknown++;}
       if(yes>5||yes+unknown<5)return 0;
       if(unknown&&(yes===5||yes+unknown===5)){const s=yes===5?-1:1;for(const l of row)if(!val[Math.abs(l)]){add(s*l);change=true;}}}
   }
   if(!best||val[Math.abs(best)]){best=0;for(let i=1;i<val.length;i++)if(!val[i]){best=i;break;}}
   if(!best)return 1;
   const k=trail.length;add(best);const a=solve();if(a!==0)return a;clear(k);add(-best);const b=solve();if(b!==0)return b;clear(k);return 0;
 }
 const outcome=solve();if(outcome!==1)return {outcome,nodes};
 const outgoing=rows.map((r,i)=>r.reduce((m,l)=>{const direction=l>0?val[l]:-val[-l];if(direction<=0)return m;const pair=ends[Math.abs(l)];return m|1<<(pair[0]===i?pair[1]:pair[0]);},0));
 return {outcome,nodes,outgoing};
}
const gs=require('../../remaining-defects/cubic14.json').graphs;
const {cycleObstructions,hitBound}=require('../../blank-cycle-cover/cover.cjs');
const result=[];
for(let id=0;id<gs.length;id++){const g=gs[id],ms=cycleObstructions(g);
 if(!hitBound(ms,14,6).fit)continue;
 const rows=[];const r=constrainedCovers(ms,14,6,2,v=>rows.push(v.slice().sort((a,b)=>a-b)));
 if(new Set(rows.map(a=>a.join(','))).size!==rows.length)throw Error('duplicate');
 const {automorphisms,representatives}=reduce(g,rows),core=orientationCore(g);
 const tests=representatives.map(q=>testOrientation(core,q));
 if(tests.some(t=>t.nodes!==1||t.outcome!==0))throw Error('unexpected orientation case');
 result.push({id,families:r.solutions,nodes:r.nodes,automorphisms,orbits:representatives.length,orientations:0,solverNodes:tests.length});
}
if(result.length!==76 || result.reduce((s,v)=>s+v.orbits,0)!==10889)throw Error('incomplete');
console.log(JSON.stringify(result));
