"use strict";
// A stabilizer-chain transversal. Every automorphism fixing 0,...,i-1
// sends i to exactly one listed target. Once a transporter to that target
// is removed, it fixes 0,...,i, proving the generators complete.
function directGroup(n,word,z=-1,D=0){
 const degree=Array(n).fill(0),co=Array.from({length:n},()=>new Uint8Array(n)),edge=new Uint8Array(1<<n);
 let bit=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,bit++)
  if(word[bit]==="1"){edge[1<<a|1<<b|1<<c]=1;degree[a]++;degree[b]++;degree[c]++;
   for(const [x,y]of [[a,b],[a,c],[b,c]]){co[x][y]++;co[y][x]++;}}
 const type=Array.from({length:n},(_,v)=>[v===z?2:D>>v&1,degree[v]].join(","));
 let col=type;
 for(let r=0;r<n;r++){
   const key=col.map((s,v)=>s+":"+col.map((t,w)=>t+"."+co[v][w]).sort().join(","));
   const lookup=new Map([...new Set(key)].sort().map((s,i)=>[s,String(i)]));
   const next=key.map(s=>lookup.get(s));
   const refined=next.some((v,i)=>next.some((w,j)=>v!==w&&col[i]===col[j]));
   col=next;if(!refined)break;
 }
 const compatible=col.map(s=>col.map((c,j)=>c===s?j:-1).filter(j=>j>=0));
 const generators=[],sizes=[];let nodes=0;
 function find(fixed,from,to){
   if(col[from]!==col[to])return null;
   const values=new Int8Array(n).fill(-1),mapped=[];
   let occupied=0;
   function fits(x,y){
     if((occupied>>y&1)||col[x]!==col[y])return false;
     for(let j=0;j<mapped.length;j++){
       const a=mapped[j],A=values[a];if(co[x][a]!==co[y][A])return false;
       for(let k=0;k<j;k++){
         const b=mapped[k],B=values[b];
         if(edge[1<<x|1<<a|1<<b]!==edge[1<<y|1<<A|1<<B])return false;
       }
     }
     return true;
   }
   function set(x,y){values[x]=y;mapped.push(x);occupied|=1<<y;}
   for(let i=0;i<fixed;i++)set(i,i);
   if(!fits(from,to))return null;set(from,to);
   function extend(){
     nodes++;
     if(mapped.length===n)return Array.from(values);
     let choose=-1,domain=null;
     for(let x=0;x<n;x++)if(values[x]<0){
       const candidates=compatible[x].filter(y=>fits(x,y));
       if(!candidates.length)return null;
       if(domain===null||candidates.length<domain.length){choose=x;domain=candidates;}
     }
     for(const y of domain){
       set(choose,y);const answer=extend();if(answer)return answer;
       mapped.pop();values[choose]=-1;occupied&=~(1<<y);
     }
     return null;
   }
   return extend();
 }
 let order=1n;
 for(let i=0;i<n;i++){
   let reachable=1;
   for(const t of compatible[i])if(t>i){const p=find(i,i,t);if(!p)continue;
     if(p.some((v,x)=>x<i&&v!==x)||p[i]!==t||new Set(p).size!==n)throw Error("transversal");
     for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)
       if(edge[1<<a|1<<b|1<<c]!==edge[1<<p[a]|1<<p[b]|1<<p[c]])throw Error("invalid symmetry");
     if(z>=0&&(p[z]!==z || p.some((v,x)=>(D>>x&1)!==(D>>v&1))))throw Error("flag symmetry");
     reachable++;generators.push(p);
   }
   sizes.push(reachable);order*=BigInt(reachable);
 }
 return {n,generators,sizes,order:String(order),searchNodes:nodes};
}

function markedPhysical(n,word,z,colors){
 const N=n+2,m=new Uint8Array(1<<N),co=Array.from({length:N},()=>new Uint16Array(N)),degree=new Uint16Array(N);
 const put=(a,b,c)=>{m[1<<a|1<<b|1<<c]=1;degree[a]++;degree[b]++;degree[c]++;for(const [x,y] of [[a,b],[a,c],[b,c]]){co[x][y]++;co[y][x]++;}};
 let p=0,t=0;
 for(let x=0;x<n;x++){
   if(x!==z)put(0,1,x+2);
   for(let y=x+1;y<n;y++){
     const col=colors[p++];if(col==="D"||col==="1")put(0,x+2,y+2);if(col==="D"||col==="0")put(1,x+2,y+2);
     for(let w=y+1;w<n;w++)if(word[t++]==="1")put(x+2,y+2,w+2);
   }
 }
 return {N,m,co,degree};
}
function rootsEquivalent(G,A,B){
 const {N,m,co,degree}=G;
 const signature=Array.from({length:N},(_,i)=>degree[i]+":"+Array.from(co[i]).sort((x,y)=>x-y).join(","));
 function test(a,b){
  if(signature[0]!==signature[a]||signature[1]!==signature[b]||co[0][1]!==co[a][b])return false;
  const perm=new Int8Array(N).fill(-1);
  perm[0]=a;perm[1]=b;
  const assigned=[0,1];let targets=1<<a|1<<b;
  function go(){
   if(assigned.length===N)return true;
   let best=-1,cand=null;
   for(let i=0;i<N;i++)if(perm[i]<0){
    const allow=[];
    for(let j=0;j<N;j++)if(!(targets>>j&1)&&signature[i]===signature[j]){
      let ok=true;
      for(let p=0;ok&&p<assigned.length;p++){
        let v=assigned[p],V=perm[v];if(co[i][v]!==co[j][V]){ok=false;break;}
        for(let q=0;q<p;q++){let u=assigned[q],U=perm[u];if(m[1<<i|1<<v|1<<u]!==m[1<<j|1<<V|1<<U]){ok=false;break;}}
      }
      if(ok)allow.push(j);
    }
    if(!allow.length)return false;
    if(!cand||allow.length<cand.length){best=i;cand=allow;}
   }
   for(const j of cand){assigned.push(best);perm[best]=j;targets|=1<<j;
     if(go())return true;assigned.pop();perm[best]=-1;targets&=~(1<<j);}
   return false;
  }
  return go();
 }
 return test(A,B)||test(B,A);
}
function remarkProfile(word,z,colors){
 const G=markedPhysical(15,word,z,colors),other=[];
 let runner=0;
 for(let i=0;i<G.N;i++)for(let j=i+1;j<G.N;j++)if(i!==0||j!==1){runner=Math.max(runner,G.co[i][j]);if(G.co[i][j]===14)other.push([i,j]);}
 if(G.co[0][1]!==14||other.length>1||runner>14)throw Error("unexpected codegree roster");
 return {second:runner,other:other[0]||null,interchange:other.length?rootsEquivalent(G,...other[0]):false};
}
function prepareIso(n,w,marked=0) {
 const m=new Uint8Array(1<<n),deg=new Uint16Array(n),co=Array.from({length:n},()=>new Uint8Array(n)),tr=[];
 let t=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(w[t]==="1"){
  tr.push([a,b,c]);m[1<<a|1<<b|1<<c]=1;deg[a]++;deg[b]++;deg[c]++;
  for(const[x,y]of[[a,b],[a,c],[b,c]]){co[x][y]++;co[y][x]++;}
 }
 let col=Array.from({length:n},(_,i)=>(marked>>i&1)+"-"+deg[i]);
 for(let it=0;it<n;it++){
  const keys=col.map((s,v)=>s+":"+col.map((q,i)=>q+","+co[v][i]).sort().join(";"));
  const uniq=[...new Set(keys)].sort(),dict=new Map(uniq.map((s,i)=>[s,i])),next=keys.map(q=>dict.get(q));
  if(!next.some((v,i)=>next.some((k,j)=>k!==v&&col[i]===col[j]))){col=next;break;}
  col=next;
 }
 const palette=col.map((x,i)=>[x,deg[i],marked>>i&1].join(":")).sort();
 const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
  pairs.push(JSON.stringify([Math.min(col[i],col[j]),Math.max(col[i],col[j]),co[i][j]]));
 const triColors=tr.map(f=>f.map(i=>col[i]).sort((x,y)=>x-y).join(",")).sort();
 const key=palette.join("/")+"|"+pairs.sort().join("/")+"|"+triColors.join("/");
 return {n,m,co,col,key};
}
function exactIso(A,B) {
 if(A.key!==B.key)return false;
 const n=A.n,p=new Int8Array(n).fill(-1),assigned=[];
 let taken=0;
 function visit(){
  if(assigned.length===n)return true;
  let pivot=-1,best=null;
  for(let a=0;a<n;a++)if(p[a]<0){
   const ls=[];
   for(let b=0;b<n;b++)if(!(taken>>b&1)&&A.col[a]===B.col[b]){
    let ok=true;
    for(let j=0;ok&&j<assigned.length;j++){
      const x=assigned[j];if(A.co[a][x]!==B.co[b][p[x]]){ok=false;break;}
      for(let k=0;k<j;k++){const y=assigned[k];if(A.m[1<<a|1<<x|1<<y]!==B.m[1<<b|1<<p[x]|1<<p[y]]){ok=false;break;}}
    }
    if(ok)ls.push(b);
   }
   if(!ls.length)return false;
   if(!best||best.length>ls.length){pivot=a;best=ls;}
  }
  for(const y of best){p[pivot]=y;assigned.push(pivot);taken|=1<<y;if(visit())return true;assigned.pop();taken&=~(1<<y);p[pivot]=-1;}
  return false;
 }
 return visit();
}
function isoAudit(e,oldWords,roster,allBuckets,collisionCache){
 const n=17,expected=roster.flatMap(g=>g.cases.flatMap(c=>c.representatives.map(row=>({g,c,row}))));
 let mass=0,seen=0,checks=0,collisions=0,groupNodes=0;
 for(const {g,c,row}of expected){
   const full=markedPhysical(15,oldWords[g.oldIndex],c.z,row.colour),w=[];
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let d=b+1;d<n;d++)w.push(full.m[1<<a|1<<b|1<<d]?"1":"0");
   const word=w.join(""),A=prepareIso(17,word,3);
   function hash(s){let a=2166136261,b=0x13579bdf;for(let i=0;i<s.length;i++){const x=s.charCodeAt(i);a=Math.imul(a^x,16777619);b=Math.imul(b+x,3432918353)^(b>>>7);}return a+":"+b;}
   const key=hash(A.key),past=allBuckets.get(key)||[];
   for(const other of past){checks++;let B=collisionCache.get(other);if(!B){B=prepareIso(17,other,3);if(collisionCache.size<150)collisionCache.set(other,B);}
     if(exactIso(A,B))throw Error("duplicate marked type");
   }
   collisions+=past.length>0;past.push(word);allBuckets.set(key,past);
   const group=directGroup(17,word,0,2);groupNodes+=group.searchNodes;
   const mult=Number(c.flagStabilizer)/Number(group.order);
   if(mult!==row.orderedOrbit)throw Error("independent stabilizer mismatch");
   if(row.rootExchange)throw Error("unexpected swap");
   mass+=2*mult*c.flagOrbit;seen++;
 }
 return {e,types:seen,orderedRootTransportNodes:groupNodes,independentlyWeightedMass:mass,
   exactPhysicalPairIsomorphismTests:checks,hashCollisionCandidates:collisions};
}
"use strict";
const fs=require("node:fs"),path=require("node:path"),cp=require("node:child_process");
const repo=process.argv[2],dir=__dirname;
const ids={274:"8fac6197c01e184b08e8e3ea4d1832b4155132d1",275:"30ed884ef24c8f95d9d9dcfa35dcf0fa00b55601"};
const buckets=new Map(),cache=new Map(),out=[];
for(const e of [274,275]){
 const words=cp.execFileSync("git",["-C",repo,"cat-file","blob",ids[e]],{encoding:"utf8"}).trim().split(/\s+/);
 const byOld=new Map();
 for(const l of fs.readFileSync(path.join(dir,"representatives-"+e+".tsv"),"utf8").trim().split("\n")){
  const [old,z,D,flagOrbit,stab,ordered,pair,swap,colour]=l.split("\t");
  const g=byOld.get(+old)||{oldIndex:+old,cases:[]};g.cases.push({z:+z,D:+D,flagOrbit:+flagOrbit,flagStabilizer:stab,representatives:[{orderedOrbit:+ordered,pairOrbit:+pair,rootExchange:swap==="1",colour}]});byOld.set(+old,g);
 }
 out.push(isoAudit(e,words,[...byOld.values()],buckets,cache));
}
const expected=JSON.parse(fs.readFileSync(path.join(dir,"independent.json"),"utf8"));
if(JSON.stringify(out)!==JSON.stringify(expected.twoIndependentMassAudits))throw Error("independent mass census mismatch");
console.log(JSON.stringify(out,null,2));

function directedEquivalence(G,A,B){
 const {N,m,co,degree}=G;
 const signature=Array.from({length:N},(_,i)=>degree[i]+":"+Array.from(co[i]).sort((x,y)=>x-y).join(","));
 function test(a,b){
  if(signature[0]!==signature[a]||signature[1]!==signature[b]||co[0][1]!==co[a][b])return false;
  const perm=new Int8Array(N).fill(-1);
  perm[0]=a;perm[1]=b;
  const assigned=[0,1];let targets=1<<a|1<<b;
  function go(){
   if(assigned.length===N)return true;
   let best=-1,cand=null;
   for(let i=0;i<N;i++)if(perm[i]<0){
    const allow=[];
    for(let j=0;j<N;j++)if(!(targets>>j&1)&&signature[i]===signature[j]){
      let ok=true;
      for(let p=0;ok&&p<assigned.length;p++){
        let v=assigned[p],V=perm[v];if(co[i][v]!==co[j][V]){ok=false;break;}
        for(let q=0;q<p;q++){let u=assigned[q],U=perm[u];if(m[1<<i|1<<v|1<<u]!==m[1<<j|1<<V|1<<U]){ok=false;break;}}
      }
      if(ok)allow.push(j);
    }
    if(!allow.length)return false;
    if(!cand||allow.length<cand.length){best=i;cand=allow;}
   }
   for(const j of cand){assigned.push(best);perm[best]=j;targets|=1<<j;
     if(go())return true;assigned.pop();perm[best]=-1;targets&=~(1<<j);}
   return false;
  }
  return go();
 }
 return test(A,B);
}

const dropped=new Map();let total=0,unmarkedClasses=0,unmarkedDuplicates=0,physicalRootSwaps=0,unmarkedComparisons=0;
for(const e of [274,275]){
 const words=cp.execFileSync("git",["-C",repo,"cat-file","blob",ids[e]],{encoding:"utf8"}).trim().split(/\s+/);
 for(const l of fs.readFileSync(path.join(dir,"representatives-"+e+".tsv"),"utf8").trim().split("\n")){
  const [id,z,D,flags,stab,ordered,pair,swap,col]=l.split("\t"),G=markedPhysical(15,words[+id],+z,col);
  total++;
  if(directedEquivalence(G,1,0))physicalRootSwaps++;
  let word="";for(let a=0;a<17;a++)for(let b=a+1;b<17;b++)for(let c=b+1;c<17;c++)word+=G.m[1<<a|1<<b|1<<c]?"1":"0";
  const A=prepareIso(17,word);let hash=2166136261;for(let j=0;j<A.key.length;j++)hash=Math.imul(hash^A.key.charCodeAt(j),16777619);
  const group=dropped.get(hash)||[];let found=false;
  for(const w of group){unmarkedComparisons++;if(exactIso(A,prepareIso(17,w))){found=true;break;}}
  if(found)unmarkedDuplicates++;else{unmarkedClasses++;group.push(word);dropped.set(hash,group);}
 }
}
const unmarked={total,physicalRootSwaps,unmarkedClasses,unmarkedDuplicates,unmarkedComparisons};
if(JSON.stringify(unmarked)!==JSON.stringify(expected.independentFullGraphCount))throw Error("unmarked equivalence census mismatch");
console.log(JSON.stringify(unmarked));
