"use strict";
function model(n) {
 const triples=[],pairs=[],quad=[],pm=[],tm=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pm.push([i,j]);pairs.push(1<<i|1<<j);for(let k=j+1;k<n;k++){triples.push(1<<i|1<<j|1<<k);tm.push([i,j,k]);}}
 const index=new Map(triples.map((t,i)=>[t,i])),face=pm.map(([a,b])=>tm.map((t,i)=>t.includes(a)&&t.includes(b)?i:-1).filter(i=>i>=0));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)quad.push([index.get(1<<a|1<<b|1<<c),index.get(1<<a|1<<b|1<<d),index.get(1<<a|1<<c|1<<d),index.get(1<<b|1<<c|1<<d)]);
 return {n,triples,pairs,quad,pm,tm,face,index};
}

"use strict";
const pop16=new Uint8Array(65536);for(let b=1;b<65536;b++)pop16[b]=1+pop16[b&(b-1)];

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
"use strict";
// A stabilizer-chain transversal. Every automorphism fixing 0,...,i-1
// sends i to exactly one listed target. Once a transporter to that target
// is removed, it fixes 0,...,i, proving the generators complete.
function ordinaryGroup(word,z=-1,D=0,n=15){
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

function transport(A,B) {
 if(A.key!==B.key)return null;let solution=null;
 const n=A.n,p=new Int8Array(n).fill(-1),assigned=[];
 let taken=0;
 function visit(){
  if(assigned.length===n){solution=Array.from(p);return true;}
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
 visit();return solution;
}
function extendOrbits13(word,starts,cap=1000000){
 const g=ordinaryGroup(word,-1,0,13),map=new Map,orbits=[];
 const named=H=>String.fromCharCode(...H);
 const pairMasks=g.generators.map(p=>{
   const v=new Uint16Array(8192);for(let m=1;m<v.length;m++)v[m]=v[m&(m-1)]|1<<p[31-Math.clz32(m&-m)];
   return v;
 });
 for(const source of starts){
   const key=named(source.H);if(map.has(key))continue;
   const queue=[source.H];map.set(key,{...source,orbit:orbits.length});
   for(let head=0;head<queue.length;head++){
    const H=queue[head];for(let j=0;j<g.generators.length;j++){
      const p=g.generators[j],shift=pairMasks[j],other=Array(13).fill(0);
      for(let i=0;i<13;i++)other[p[i]]=shift[H[i]];
      const name=named(other);if(map.has(name))continue;
      const h={i:source.i,v:source.v,H:other,orbit:orbits.length};map.set(name,h);queue.push(other);
      if(map.size>cap)throw Error("orbit budget");
    }
   }
   orbits.push(queue.length);
 }
 return {group:g.order,orbitSizes:orbits,attachments:[...map.values()]};
}
function buildMarkedOld15(word,z,colour){
 const n=13,edges=[],W=[];let p=0,k=0;
 for(let x=0;x<n;x++){if(x!==z)edges.push(3|1<<(x+2));for(let y=x+1;y<n;y++){const col=colour[p++],t=1<<(x+2)|1<<(y+2);
   if(col==="D"||col==="1")edges.push(t|1);if(col==="D"||col==="0")edges.push(t|2);
   for(let w=y+1;w<n;w++)if(word[k++]==="1")edges.push(t|1<<(w+2));
 }}
 if(edges.length!==269)throw Error('incorrect full15 size');return edges;
}
function catalogueParents(old14,e14,coreWords,rowsByOld) {
 const n=14,M14=model(14),M13=model(13);
 const candidates=new Map(),byDeg=new Set();
 for(const e of [173,174])for(const g of rowsByOld[e]){
  const w=coreWords[e][g.idx],A=prepareIso(13,w),deg=Array(13).fill(0);M13.tm.forEach((t,j)=>{if(w[j]==="1")for(const v of t)deg[v]++;});
  const key=deg.sort((a,b)=>a-b).join(",");byDeg.add(e+":"+key);
  const a=candidates.get(e+":"+A.key)||[];a.push({e,i:g.idx,A});candidates.set(e+":"+A.key,a);
 }
 const hits=new Map(),pairs=Array.from({length:n},()=>new Uint16Array(n)),deg=new Uint16Array(n);let tests=0,found=0;
 for(const [i,w]of old14.entries()){
  for(const r of pairs)r.fill(0);deg.fill(0);
  for(let j=0;j<w.length;j++)if(w[j]==="1"){const[a,b,c]=M14.tm[j];deg[a]++;deg[b]++;deg[c]++;for(const[x,y,z]of[[a,b,c],[b,a,c],[a,c,b],[c,a,b],[b,c,a],[c,b,a]])pairs[x][y]|=1<<z;}
  for(let v=0;v<n;v++){
   const e=e14-deg[v];if(e!==173&&e!==174)continue;
   const keep=Array.from({length:n},(_,j)=>j).filter(j=>j!==v);
   const d=keep.map(j=>deg[j]-pop16[pairs[v][j]]);
   if(!byDeg.has(e+":"+d.sort((a,b)=>a-b).join(",")))continue;
   const old=M13.tm.map(([a,b,c])=>pairs[keep[a]][keep[b]]>>keep[c]&1?"1":"0").join("");
   const B=prepareIso(13,old),oks=candidates.get(e+":"+B.key);if(!oks)continue;
   for(const g of oks){
    tests++;const perm=transport(g.A,B);if(!perm)continue;found++;
    const stem=e+":"+g.i,entries=hits.get(stem)||new Map(),H=Array(13).fill(0);
    for(let x=0;x<13;x++)for(let y=x+1;y<13;y++)if(pairs[v][keep[perm[x]]]>>keep[perm[y]]&1){
      H[x]|=1<<y;H[y]|=1<<x;}
    const key=H.join(",");if(!entries.has(key))entries.set(key,{i,v,H});
    hits.set(stem,entries);break;
   }
  }
 }
 return {tests,found,byCore:Object.fromEntries([...hits.entries()].map(([k,v])=>[k,[...v.values()]]))};
}
function compatible15(coreWord,row,attachments,goal=333){
 const pop=pop16,pairs=[];for(let x=0;x<13;x++)for(let y=x+1;y<13;y++)pairs.push([x,y]);
 const found={},sets=[];let probes=0,best=0,bestAt=null;
 function independent(H,L){
   const available=new Int16Array(13);for(let i=0;i<13;i++)available[i]=H[i]&L[i];
   let maximum=0,mark=0;
   function visit(C,S,size){if(size>maximum){maximum=size;mark=S;}for(let x=C;x;x&=x-1){
     if(size+pop[x]<=maximum)break;const p=x&-x,i=31-Math.clz32(p);visit((x^p)&~available[i],S|p,size+1);
   }}
   visit(8191,0,0);return [maximum,mark];
 }
 for(const r of row.rr)for(const colour of r.c){
   const red=new Uint16Array(13),blue=new Uint16Array(13);
   for(let j=0;j<pairs.length;j++){const[a,b]=pairs[j],c=colour[j];
    if(c==="D"||c==="1"){red[a]|=1<<b;red[b]|=1<<a;}
    if(c==="D"||c==="0"){blue[a]|=1<<b;blue[b]|=1<<a;}}
   for(const h of attachments){
    probes++;const deg=h.H.reduce((s,v)=>s+pop[v],0)/2,a=independent(h.H,red),b=independent(h.H,blue),total=269+deg+a[0]+b[0];
    if(total>best){best=total;bestAt=[h.i,h.v,r.z,r.D,a[0],b[0]];}
    if(total<goal)continue;
    const E=buildMarkedOld15(coreWord,r.z,colour);for(const [x,y]of pairs)if(h.H[x]>>y&1)E.push(1<<15|1<<(x+2)|1<<(y+2));
    for(let i=0;i<13;i++){if(a[1]>>i&1)E.push(1<<15|1|1<<(i+2));if(b[1]>>i&1)E.push(1<<15|2|1<<(i+2));}
    while(E.length>goal){const i=E.findIndex(x=>(x&3)!==3);E.splice(i,1);}
    return {probes,best,bestAt,edges:E.sort((a,b)=>a-b),colour,H:h.H,z:r.z,D:r.D};
   }
 }
 return {probes,best,bestAt};
}
function alphaSplit13(H,L){
 const lo=6,hi=7,all=new Int16Array(13);for(let i=0;i<13;i++)all[i]=H[i]&L[i];
 const A=new Uint8Array(128),R=new Uint16Array(64),sz=new Int8Array(64);
 for(let m=1;m<128;m++){const low=m&-m,x=31-Math.clz32(low),rest=m^low;
  A[m]=Math.max(A[rest],1+A[rest&~(all[x+lo]>>lo)]);}
 let best=A[127];
 for(let m=1;m<64;m++){const p=m&-m,x=31-Math.clz32(p),v=m^p;
  if(sz[v]<0||(v&all[x])){sz[m]=-1;continue;}
  sz[m]=sz[v]+1;R[m]=R[v]|all[x];best=Math.max(best,sz[m]+A[127&~(R[m]>>lo)]);
 }
 return best;
}
function joinCount(core,row,inputs){
 const pairs=[];for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)pairs.push([a,b]);
 const seen={},counts={};let calls=0,marks=0,maximum=0;
 for(const r of row.rr)for(const color of r.c){
  marks++;const L0=new Int16Array(13),L1=new Int16Array(13);
  for(let j=0;j<pairs.length;j++){const[a,b]=pairs[j],v=color[j];if(v==="1"||v==="D"){L0[a]|=1<<b;L0[b]|=1<<a;}
    if(v==="0"||v==="D"){L1[a]|=1<<b;L1[b]|=1<<a;}}
  for(const h of inputs){calls++;
   const d=h.H.reduce((s,w)=>s+pop16[w],0)/2,
    t=269+d+alphaSplit13(h.H,L0)+alphaSplit13(h.H,L1);
   counts[t]=(counts[t]||0)+1;maximum=Math.max(maximum,t);
  }
 }
 return {calls,marks,maximum,counts};
}
function searchLowOld13(n,word,z,colour,qold,k,goal=333){
 const q13=word.split("1").length-1,h=qold-q13,d=goal-269,doubles=[],missing=[],pairs=[],id=Array.from({length:n},()=>Array(n).fill(-1));
 const old=[],dual=new Int16Array(n),red=new Int16Array(n),blue=new Int16Array(n);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const j=pairs.length;id[a][b]=id[b][a]=j;pairs.push([a,b]);const c=colour[j];
  if(c==="X")missing.push(j);if(c==="D"){doubles.push(j);dual[a]|=1<<b;dual[b]|=1<<a;}
  if(c==="1"||c==="D"){red[a]|=1<<b;red[b]|=1<<a;}if(c==="0"||c==="D"){blue[a]|=1<<b;blue[b]|=1<<a;}
 }
 let bit=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,bit++)
   if(word[bit]==="1")old.push([id[a][b],id[a][c],id[b][c]]);
 if(missing.length!==k)throw Error("old missing mismatch");
 const all=(1<<n)-1,shared=d-h-n,interior=[new Uint8Array(all+1),new Uint8Array(all+1),new Uint8Array(all+1)];
 for(let s=1;s<=all;s++){
  const p=s&-s,v=31-Math.clz32(p),rest=s^p;
  interior[0][s]=interior[0][rest]+pop16[red[v]&rest];
  interior[1][s]=interior[1][rest]+pop16[blue[v]&rest];
  interior[2][s]=interior[2][rest]+pop16[dual[v]&rest];
 }
 let tried=0,eligible=0,hits=0,nodes=0,must=0;
 for(const j of missing){const[a,b]=pairs[j];must|=1<<a|1<<b;}
 const marks=new Uint8Array(pairs.length);
 for(let I=0;I<=all;I++)if(pop16[I]===shared&&(I&must)===must){
  const leftover=all^I;
  for(let only=leftover;;only=(only-1)&leftover){
   tried++;
   const A=I|only,B=I|(leftover^only),limit=78-interior[0][A]-interior[1][B]+interior[2][I]-h;
   if(limit>=0){
    eligible++;
    for(let j=0;j<pairs.length;j++){const[a,b]=pairs[j],mask=1<<a|1<<b,c=colour[j];
     marks[j]=((A&mask)===mask&&(c==="1"||c==="D"))||((B&mask)===mask&&(c==="0"||c==="D"))?0:1;
    }
    const missSet=new Set(missing),candidates=[];let impossible=false;
    for(const f of old)if(marks[f[0]]&&marks[f[1]]&&marks[f[2]]){
      const t=f.filter(p=>!missSet.has(p));if(!t.length){impossible=true;break;}candidates.push(t);
    }
    if(!impossible){
     function find(cs,budget,choice){
      nodes++;if(!cs.length)return choice;if(!budget)return null;
      const used=new Uint8Array(pairs.length);let packing=0;
      for(const c of cs)if(c.every(v=>!used[v])){if(++packing>budget)return null;for(const v of c)used[v]=1;}
      let best=cs[0];for(const c of cs)if(c.length<best.length)best=c;
      for(const v of best){const r=find(cs.filter(c=>!c.includes(v)),budget-1,[...choice,v]);if(r)return r;}
      return null;
     }
     const cut=find(candidates,limit,[]);
     if(cut){
       const F=buildMarkedOld15(word,z,colour),omit=new Set(cut);
       for(let p=0;p<pairs.length;p++)if(marks[p]&&!omit.has(p)&&omit.size<limit&&!missSet.has(p))omit.add(p);
       for(let p=0;p<pairs.length;p++)if(marks[p]&&!omit.has(p)){const[a,b]=pairs[p];F.push(1<<15|1<<(a+2)|1<<(b+2));}
       for(let v=0;v<n;v++){if(A>>v&1)F.push(1<<15|1|1<<(v+2));if(B>>v&1)F.push(1<<15|2|1<<(v+2));}
       return {tried,eligible,nodes,hits:1,I,A,B,cut:[...omit],edges:F.sort((a,b)=>a-b)};
     }
    }
   }
   if(!only)break;
  }
 }
 return {tried,eligible,nodes,hits};
}
function packingReplay(word,colour,q){
 const n=13,P=Array.from({length:13},()=>Array(13).fill(-1)),pairs=[],trip=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){P[i][j]=P[j][i]=pairs.length;pairs.push([i,j]);}
 let pos=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++,pos++)if(word[pos]==='1')trip.push([P[i][j],P[j][k],P[k][i]]);
 const h=q-trip.length,r=51-h,full=8191,F=[],mR=Array(n).fill(0),mB=Array(n).fill(0),mD=Array(n).fill(0);
 for(let i=0;i<78;i++){const [x,y]=pairs[i],w=colour[i];
   for(const L of (w==='0'?[mB]:w==='1'?[mR]:w==='D'?[mB,mR,mD]:[])){L[x]|=1<<y;L[y]|=1<<x;}
   if(w==='X')F.push([x,y]);
 }
 if(trip.length===174&&F.length!==1)return {tested:0,eligible:0};
 const qcount=L=>{const arr=new Uint8Array(8192);for(let mask=1;mask<=8191;mask++){
   const v=31-Math.clz32(mask),rest=mask^(1<<v);arr[mask]=arr[rest]+pop16[L[v]&rest];
 }return arr;};
 const Rc=qcount(mR),Bc=qcount(mB),Dc=qcount(mD);
 let tested=0,eligible=0;const state=new Uint8Array(78);
 for(let S=0;S<8192;S++)if(pop16[S]===r&&F.every(([x,y])=>(S>>x&1)&&(S>>y&1))){
  const privateV=full^S;
  for(let R=privateV;;R=privateV&(R-1)){
   tested++;const Red=R|S,Blue=full^R,k=78-h-Rc[Red]-Bc[Blue]+Dc[S];
   if(k>=0){eligible++;for(let j=0;j<78;j++){
    const[a,b]=pairs[j],p=1<<a|1<<b;
    state[j]=colour[j]==='X'?2:((colour[j]!=='0'&&(Red&p)===p)||(colour[j]!=='1'&&(Blue&p)===p))?0:1;
   }
   let steps=0;for(const t of trip)if(t.every(j=>state[j]!==0)){
    for(const j of t)if(state[j]===1)state[j]=0;
    if(++steps>k)break;
   }
   if(steps<=k)throw Error('greedy lower certificate failed at '+[S,Red,Blue,k,steps]);
   }
   if(!R)break;
  }
 }
 return {tested,eligible};
}

function oneHoleTransport(old14,q,words,reps){
 const N=14,R=Array.from({length:14},(_,i)=>i),indices=Array.from({length:14},(_,v)=>R.filter(w=>w!==v));
 const M13=model(13),M14=model(14),entries=new Map(),degrees=new Set(),hit=new Map;
 for(const e of [173,174])for(const r of reps[e]){
   const word=words[e][r.idx],A=prepareIso(13,word),key=e+':'+A.key,ps=Array(13).fill(0);
   M13.tm.forEach((t,i)=>{if(word[i]==='1')for(const j of t)ps[j]++;});
   degrees.add(e+':'+ps.sort((a,b)=>a-b).join(','));const list=entries.get(key)||[];list.push({A,index:r.idx});entries.set(key,list);
 }
 const status={words:old14.length,allDefects:0,qualified:0,degreeCompatible:0,isoTests:0,matched:0};
 for(const [idx,word]of old14.entries()){
   const g=Array.from({length:N},()=>new Uint16Array(N)),p=new Uint8Array(N);
   M14.tm.forEach(([a,b,c],i)=>{if(word[i]==='1'){p[a]++;p[b]++;p[c]++;g[a][b]|=1<<c;g[b][a]|=1<<c;g[b][c]|=1<<a;g[c][b]|=1<<a;g[a][c]|=1<<b;g[c][a]|=1<<b;}});
   for(const [j,[a,b,c]]of M14.tm.entries())if(word[j]==='0'){
     const witnesses=g[a][b]&g[a][c]&g[b][c];if(pop16[witnesses]!==1)continue;status.allDefects++;
     const v=31-Math.clz32(witnesses),e=q-p[v]+1;if(e!==173&&e!==174)continue;status.qualified++;
     const keep=indices[v],add=1<<a|1<<b|1<<c,ds=keep.map(x=>p[x]-pop16[g[v][x]]+(add>>x&1));
     if(!degrees.has(e+':'+ds.sort((a,b)=>a-b).join(',')))continue;status.degreeCompatible++;
     const old=M13.tm.map(([i,j,k])=>{const x=keep[i],y=keep[j],z=keep[k];return (g[x][y]>>z&1)||(add===(1<<x|1<<y|1<<z))?'1':'0';}).join(''),B=prepareIso(13,old),targets=entries.get(e+':'+B.key);
     if(!targets)continue;
     for(const {A,index}of targets){status.isoTests++;const perm=transport(A,B);if(!perm)continue;status.matched++;
      const H=Array(13).fill(0),oldBit=perm.reduce((acc,dst,src)=>acc|(add>>keep[dst]&1)<<src,0);
      for(let x=0;x<13;x++)for(let y=x+1;y<13;y++)if(g[v][keep[perm[x]]]>>keep[perm[y]]&1){H[x]|=1<<y;H[y]|=1<<x;}
      const stem=e+':'+index,table=hit.get(stem)||new Map,key=H.join(',')+'@'+oldBit;
      if(!table.has(key))table.set(key,{i:idx,v,H,oldBit});hit.set(stem,table);break;
     }
   }
 }
 return {status,byCore:Object.fromEntries([...hit].map(([k,t])=>[k,[...t.values()]]))};
}
function compatible268(coreWord,row,attachments,goal=333){
 const pop=pop16,pairs=[];for(let x=0;x<13;x++)for(let y=x+1;y<13;y++)pairs.push([x,y]);
 const found={},sets=[];let probes=0,best=0,bestAt=null;
 function independent(H,L){
   const available=new Int16Array(13);for(let i=0;i<13;i++)available[i]=H[i]&L[i];
   let maximum=0,mark=0;
   function visit(C,S,size){if(size>maximum){maximum=size;mark=S;}for(let x=C;x;x&=x-1){
     if(size+pop[x]<=maximum)break;const p=x&-x,i=31-Math.clz32(p);visit((x^p)&~available[i],S|p,size+1);
   }}
   visit(8191,0,0);return [maximum,mark];
 }
 for(const r of row.rr)for(const colour of r.c){
   const red=new Uint16Array(13),blue=new Uint16Array(13);
   for(let j=0;j<pairs.length;j++){const[a,b]=pairs[j],c=colour[j];
    if(c==="D"||c==="1"){red[a]|=1<<b;red[b]|=1<<a;}
    if(c==="D"||c==="0"){blue[a]|=1<<b;blue[b]|=1<<a;}}
   for(const h of attachments){
    probes++;const deg=h.H.reduce((s,v)=>s+pop[v],0)/2,a=independent(h.H,red),b=independent(h.H,blue),total=268+deg+a[0]+b[0];
    if(total>best){best=total;bestAt=[h.i,h.v,r.z,r.D,a[0],b[0]];}
    if(total<goal)continue;
    const repaired=coreWord.split('');let cbit=0,kept=0;for(let x=0;x<13;x++)for(let y=x+1;y<13;y++)for(let z=y+1;z<13;z++,cbit++){if(coreWord[cbit]==='1'&&(h.H[x]>>y&1)&&(h.H[x]>>z&1)&&(h.H[y]>>z&1)){kept++;repaired[cbit]='0';}}if(kept!==1)throw Error('expected single H triangle');const E=buildMarkedOld15(repaired.join(''),r.z,colour);for(const [x,y]of pairs)if(h.H[x]>>y&1)E.push(1<<15|1<<(x+2)|1<<(y+2));
    for(let i=0;i<13;i++){if(a[1]>>i&1)E.push(1<<15|1|1<<(i+2));if(b[1]>>i&1)E.push(1<<15|2|1<<(i+2));}
    while(E.length>goal){const i=E.findIndex(x=>(x&3)!==3);E.splice(i,1);}
    return {probes,best,bestAt,edges:E.sort((a,b)=>a-b),colour,H:h.H,z:r.z,D:r.D};
   }
 }
 return {probes,best,bestAt};
}
module.exports={oneHoleTransport,extendOrbits13,compatible268};
