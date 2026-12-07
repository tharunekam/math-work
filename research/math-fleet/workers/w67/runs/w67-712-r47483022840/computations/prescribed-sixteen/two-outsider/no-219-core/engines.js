"use strict";
const pop16=new Uint8Array(65536);for(let b=1;b<65536;b++)pop16[b]=1+pop16[b&(b-1)];
"use strict";
function model(n) {
 const triples=[],pairs=[],quad=[],pm=[],tm=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pm.push([i,j]);pairs.push(1<<i|1<<j);for(let k=j+1;k<n;k++){triples.push(1<<i|1<<j|1<<k);tm.push([i,j,k]);}}
 const index=new Map(triples.map((t,i)=>[t,i])),face=pm.map(([a,b])=>tm.map((t,i)=>t.includes(a)&&t.includes(b)?i:-1).filter(i=>i>=0));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)quad.push([index.get(1<<a|1<<b|1<<c),index.get(1<<a|1<<b|1<<d),index.get(1<<a|1<<c|1<<d),index.get(1<<b|1<<c|1<<d)]);
 return {n,triples,pairs,quad,pm,tm,face,index};
}

function twoOutsiderFlags(word,q,goal=333,action=()=>null,restriction=null) {
 const n=14,all=16383,pd=Array(n).fill(0),g=Array.from({length:n},()=>new Uint16Array(n)),pairId=Array.from({length:n},()=>new Uint8Array(n)),pairs=[],E=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pairId[i][j]=pairId[j][i]=pairs.length;pairs.push([i,j]);}
 let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let v=j+1;v<n;v++,k++)if(word[k]==='1'){
  E.push([pairId[i][j],pairId[i][v],pairId[j][v]]);pd[i]++;pd[j]++;pd[v]++;
  for(const [a,b,c] of [[i,j,v],[j,i,v],[i,v,j],[v,i,j],[j,v,i],[v,j,i]])g[a][b]|=1<<c;
 }
 const minDup=goal-(q+103),stats={outsidePairs:0,singleFlags:0,joins:0,good:0,histogram:{}};
 const pool=Array.from({length:n},()=>[]);
 const lowPoints=pd.reduce((m,d,v)=>m|(d===45?1<<v:0),0);
 for(let x=0;x<n;x++){
  const lim=all^(1<<x), minSize=Math.max(0,52-pd[x]),adj=g[x],dgs=new Uint8Array(n);
  const cap=pd.map(p=>p-45),tight=pd.map(p=>p-46),baseOther=pd.reduce((m,d,v)=>m|(d===46?1<<v:0),0)&lim;
  function grow(D,left,size,holes,viol){
   if(size>=minSize){
    const absent=(lim^D)&lowPoints,bad=absent|viol;
    if((bad&(bad-1))===0){
     let need=(lim^D)&baseOther;
     for(let s=D;s;s&=s-1){const v=31-Math.clz32(s&-s);if(dgs[v]>tight[v])need|=1<<v;}
     pool[x].push({D,size,must:dgs.slice(),need,bad,holes});
    }
   }
   for(let s=left;s;s&=s-1){
    if(size+pop16[s]<minSize)break;
    const p=s&-s,v=31-Math.clz32(p),old=D&adj[v],q=pop16[old];let extra=viol;
    if(q>cap[v])extra|=p;
    for(let m=old;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b);if(dgs[i]>=cap[i])extra|=b;}
    if(extra&(extra-1))continue;
    dgs[v]=q;
    for(let m=old;m;m&=m-1)dgs[31-Math.clz32(m&-m)]++;
    grow(D|p,s^p,size+1,holes+q,extra);
    for(let m=old;m;m&=m-1)dgs[31-Math.clz32(m&-m)]--;
    dgs[v]=0;
   }
  }
  grow(0,lim,0,0,0);
 }
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
  if(restriction&&!restriction.includes(u*14+v))continue;
  const U=1<<u,V=1<<v,W=all^U^V;
  function generate(x,y){const result=[[],[]],Wbit=1<<y;
   for(const f of pool[x])if(!f.bad||f.bad===Wbit){result[f.D>>y&1].push(f);stats.singleFlags++;}
   return result;}
  stats.outsidePairs++;
  const L=generate(u,v),R=generate(v,u);
  for(let duv=0;duv<=1;duv++){const caches=new Map();for(const A of L[duv]){const code=A.size*100+A.holes;let choices=caches.get(code);if(!choices){choices=R[duv].filter(B=>A.size+B.size-duv-minDup>=Math.max(A.holes,B.holes));caches.set(code,choices);}for(const B of choices){
   if(((A.need&~B.D)|(B.need&~A.D))&W)continue;
   const holesAllowed=A.size+B.size-duv-minDup;
   if(holesAllowed<Math.max(A.holes,B.holes))continue;
   const common=A.D&B.D,xyForced=(common&g[u][v])!==0;
   if(xyForced&&duv)continue;
   stats.joins++;
   let over=xyForced?1:0,meeting=0,valid=true;
   for(let s=common;s;s&=s-1){const a=31-Math.clz32(s&-s);meeting+=pop16[common&g[u][a]&g[v][a]];}
   const required=A.holes+B.holes-meeting/2+over;
   if(required>holesAllowed)continue;
   const room=new Int8Array(n);
   for(let i=0;i<n;i++){
    let shared=((common>>i)&1)?pop16[common&g[u][i]&g[v][i]]:0;
    const fixed=A.must[i]+B.must[i]-shared+(xyForced&&(i===u||i===v)?1:0);
    const d=i===u?pd[u]+13+A.size:i===v?pd[v]+13+B.size:pd[i]+14+((A.D>>i)&1)+((B.D>>i)&1);
    room[i]=d-fixed-(i===u||i===v?65:61);if(room[i]<0){valid=false;break;}
   }
   if(!valid)continue;stats.good++;const kk=required+':'+(holesAllowed-required);stats.histogram[kk]=(stats.histogram[kk]||0)+1;
   const hit=action({u,v,A:A.D,B:B.D,required,extra:holesAllowed-required,room,pairs,pairId,g,E,word,pd,q});if(hit)return {hit,stats};
  }
 }} }return {stats};
}
function defectFlags(word,q,goal=333,action=()=>null,restriction=null) {
 const n=14,all=16383,pd=Array(n).fill(0),g=Array.from({length:n},()=>new Uint16Array(n)),pairId=Array.from({length:n},()=>new Uint8Array(n)),pairs=[],E=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pairId[i][j]=pairId[j][i]=pairs.length;pairs.push([i,j]);}
 let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let v=j+1;v<n;v++,k++)if(word[k]==='1'){
  E.push([pairId[i][j],pairId[i][v],pairId[j][v]]);pd[i]++;pd[j]++;pd[v]++;
  for(const [a,b,c] of [[i,j,v],[j,i,v],[i,v,j],[v,i,j],[j,v,i],[v,j,i]])g[a][b]|=1<<c;
 }
 const minDup=goal-(q+103),stats={outsidePairs:0,singleFlags:0,joins:0,good:0,histogram:{}};
 const pool=Array.from({length:n},()=>[]);
 const lowPoints=pd.reduce((m,d,v)=>m|(d===45?1<<v:0),0);
 for(let x=0;x<n;x++){
  const lim=all^(1<<x), minSize=Math.max(0,52-pd[x]),adj=g[x],dgs=new Uint8Array(n);
  const cap=pd.map(p=>p-45),tight=pd.map(p=>p-46),baseOther=pd.reduce((m,d,v)=>m|(d===46?1<<v:0),0)&lim;
  function grow(D,left,size,holes,viol){
   if(size>=minSize){
    const absent=(lim^D)&lowPoints,bad=absent|viol;
    if((bad&(bad-1))===0){
     let need=(lim^D)&baseOther;
     for(let s=D;s;s&=s-1){const v=31-Math.clz32(s&-s);if(dgs[v]>tight[v])need|=1<<v;}
     pool[x].push({D,size,must:dgs.slice(),need,bad,holes});
    }
   }
   for(let s=left;s;s&=s-1){
    if(size+pop16[s]<minSize)break;
    const p=s&-s,v=31-Math.clz32(p),old=D&adj[v],q=pop16[old];let extra=viol;
    if(q>cap[v])extra|=p;
    for(let m=old;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b);if(dgs[i]>=cap[i])extra|=b;}
    if(extra&(extra-1))continue;
    dgs[v]=q;
    for(let m=old;m;m&=m-1)dgs[31-Math.clz32(m&-m)]++;
    grow(D|p,s^p,size+1,holes+q,extra);
    for(let m=old;m;m&=m-1)dgs[31-Math.clz32(m&-m)]--;
    dgs[v]=0;
   }
  }
  grow(0,lim,0,0,0);
 }
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
  if(restriction&&!restriction.includes(u*14+v))continue;
  const U=1<<u,V=1<<v,W=all^U^V;
  function generate(x,y){const result=[[],[]],Wbit=1<<y;
   for(const f of pool[x])if(!f.bad||f.bad===Wbit){result[f.D>>y&1].push(f);stats.singleFlags++;}
   return result;}
  stats.outsidePairs++;
  const L=generate(u,v),R=generate(v,u);
  for(let duv=0;duv<=1;duv++){const caches=new Map();for(const A of L[duv]){const code=A.size*100+A.holes;let choices=caches.get(code);if(!choices){choices=R[duv].filter(B=>A.size+B.size-duv-minDup>=Math.max(A.holes,B.holes));caches.set(code,choices);}for(const B of choices){
   if(((A.need&~B.D)|(B.need&~A.D))&W)continue;
   const holesAllowed=A.size+B.size-duv-minDup-1;
   if(holesAllowed+1<Math.max(A.holes,B.holes)||!duv)continue;
   const common=A.D&B.D,xyForced=(common&g[u][v])!==0;
   const triple=common&g[u][v];if(pop16[triple]!==1)continue;const w=31-Math.clz32(triple);
   stats.joins++;
   let over=-2,meeting=0,valid=true;
   for(let s=common;s;s&=s-1){const a=31-Math.clz32(s&-s);meeting+=pop16[common&g[u][a]&g[v][a]];}
   const required=A.holes+B.holes-meeting/2+over;
   if(required>holesAllowed)continue;
   const room=new Int8Array(n);
   for(let i=0;i<n;i++){
    let shared=((common>>i)&1)?pop16[common&g[u][i]&g[v][i]]:0;
    const fixed=A.must[i]+B.must[i]-shared-(i===u||i===v?1:i===w?2:0);
    const d=i===u?pd[u]+13+A.size:i===v?pd[v]+13+B.size:pd[i]+14+((A.D>>i)&1)+((B.D>>i)&1);
    room[i]=d-((i===u||i===v||i===w)?1:0)-fixed-(i===u||i===v?65:61);if(room[i]<0){valid=false;break;}
   }
   if(!valid)continue;stats.good++;const kk=required+':'+(holesAllowed-required);stats.histogram[kk]=(stats.histogram[kk]||0)+1;
   const m=model(14),ti=m.index.get((1<<u)|(1<<v)|(1<<w)),t=[pairId[u][v],pairId[u][w],pairId[v][w]],actual=E.filter(f=>!t.every(j=>f.includes(j)));
   if(actual.length!==E.length-1||word[ti]!=='1')throw Error('defect triangle mismatch');
   const hit=action({u,v,w,A:A.D,B:B.D,required,extra:holesAllowed-required,room,pairs,pairId,g,E:actual,word:word.slice(0,ti)+'0'+word.slice(ti+1),pd:pd.map((x,i)=>x-((i===u||i===v||i===w)?1:0)),q:q-1});if(hit)return {hit,stats};
  }
 }} }return {stats};
}
function doubleCheckFlags(word,q,goal=333,action=()=>null,restriction=null) {
 const n=14,all=16383,pd=Array(n).fill(0),g=Array.from({length:n},()=>new Uint16Array(n)),pairId=Array.from({length:n},()=>new Uint8Array(n)),pairs=[],E=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){pairId[i][j]=pairId[j][i]=pairs.length;pairs.push([i,j]);}
 let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let v=j+1;v<n;v++,k++)if(word[k]==='1'){
  E.push([pairId[i][j],pairId[i][v],pairId[j][v]]);pd[i]++;pd[j]++;pd[v]++;
  for(const [a,b,c] of [[i,j,v],[j,i,v],[i,v,j],[v,i,j],[j,v,i],[v,j,i]])g[a][b]|=1<<c;
 }
 const minDup=goal-(q+103),stats={outsidePairs:0,singleFlags:0,joins:0,good:0,histogram:{}};
 const pool=Array.from({length:n},()=>[]);
 for(let x=0;x<n;x++){
  const lim=all^(1<<x);
  for(let D=lim;;D=(D-1)&lim){const size=pop16[D];if(pd[x]+13+size>=65){
    let bad=0,need=0,forced=0;const count=[];
    for(let i=0;i<n;i++)if(i!==x){
      const d=(D>>i&1)?pop16[D&g[x][i]]:0,base=pd[i]-47+(D>>i&1);
      if(d>base+1){if(bad){bad=-1;break;}bad=1<<i;}else if(d>base)need|=1<<i;
      if(d){count.push(i,d);forced+=d;}
    }if(bad>=0){const must=new Uint8Array(n);for(let i=0;i<count.length;i+=2)must[count[i]]=count[i+1];pool[x].push({D,size,must,need,bad,holes:forced/2});}
   }if(!D)break;}
 }
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
  if(restriction&&!restriction.includes(u*14+v))continue;
  const U=1<<u,V=1<<v,W=all^U^V;
  function generate(x,y){const result=[[],[]],Wbit=1<<y;
   for(const f of pool[x])if(!f.bad||f.bad===Wbit){result[f.D>>y&1].push({...f,other:f.need&~Wbit});stats.singleFlags++;}
   return result;}
  stats.outsidePairs++;
  const L=generate(u,v),R=generate(v,u);
  for(let duv=0;duv<=1;duv++)for(const A of L[duv])for(const B of R[duv]){
   if((A.other&~B.D)||(B.other&~A.D))continue;
   const holesAllowed=A.size+B.size-duv-minDup;
   if(holesAllowed<Math.max(A.holes,B.holes))continue;
   const common=A.D&B.D,xyForced=(common&g[u][v])!==0;
   if(xyForced&&duv)continue;
   stats.joins++;
   let over=xyForced?1:0,meeting=0,valid=true;
   for(let s=common;s;s&=s-1){const a=31-Math.clz32(s&-s);meeting+=pop16[common&g[u][a]&g[v][a]];}
   const required=A.holes+B.holes-meeting/2+over;
   if(required>holesAllowed)continue;
   const room=new Int8Array(n);
   for(let i=0;i<n;i++){
    let shared=((common>>i)&1)?pop16[common&g[u][i]&g[v][i]]:0;
    const fixed=A.must[i]+B.must[i]-shared+(xyForced&&(i===u||i===v)?1:0);
    const d=i===u?pd[u]+13+A.size:i===v?pd[v]+13+B.size:pd[i]+14+((A.D>>i)&1)+((B.D>>i)&1);
    room[i]=d-fixed-(i===u||i===v?65:61);if(room[i]<0){valid=false;break;}
   }
   if(!valid)continue;stats.good++;const kk=required+':'+(holesAllowed-required);stats.histogram[kk]=(stats.histogram[kk]||0)+1;
   const hit=action({u,v,A:A.D,B:B.D,required,extra:holesAllowed-required,room,pairs,pairId,g,E,word,pd,q});if(hit)return {hit,stats};
  }
 }return {stats};
}
function colourTwoOut(o){
 const {u,v,A,B,required,extra,room,pairs,pairId,g,E,word}=o,N=pairs.length,init=new Int8Array(N),state=init;
 for(let i=0;i<14;i++){if(A>>i&1)state[pairId[u][i]]=3;if(B>>i&1)state[pairId[v][i]]=3;}
 for(const f of E){const free=f.filter(i=>state[i]!==3);if(free.length===0)return {nodes:0};if(free.length===1)state[free[0]]=2;}
 let marked=0;for(const x of state)if(x===2)marked++;if(marked!==required)throw Error('forced blank count');
 const eq=E.filter(tr=>!tr.some(i=>state[i]===2)).map(tr=>tr.filter(i=>state[i]!==3));let nodes=0;
 const get=(z,budget,left)=>{
  nodes++;
  for(;;){let forced=-1,val=0,open=0;const units=new Uint8Array(N),scores=new Uint16Array(N);
   for(const c of eq)for(const sign of [-1,1]){let num=0,last=-1,ok=false;
    for(const i of c){if(z[i]===sign||z[i]===2){ok=true;break;}if(!z[i]){num++;last=i;}}
    if(ok)continue;open++;if(!num)return null;
    if(num===1){units[last]|=sign===1?1:2;scores[last]+=400;}else for(const i of c)if(!z[i])scores[i]+=num===2?12:1;
   }if(!open)return z;
   let pick=-1,high=0;for(let i=0;i<N;i++)if(!z[i]){
    const [x,y]=pairs[i],hole=budget>0&&left[x]>0&&left[y]>0,unit=units[i];
    if(unit===3){if(!hole)return null;forced=i;val=2;break;}
    if(unit&&!hole){forced=i;val=unit===1?1:-1;break;}
    if(scores[i]>high){high=scores[i];pick=i;}
   }
   if(forced>=0){z[forced]=val;if(val===2){budget--;const[x,y]=pairs[forced];left[x]--;left[y]--;}continue;}
   if(pick<0)throw Error('No selectable pair');const[x,y]=pairs[pick],unit=units[pick];
   const choices=unit?[unit===1?1:-1]:[1,-1];
   for(const t of choices){const n=z.slice();n[pick]=t;const r=get(n,budget,left.slice());if(r)return r;}
   if(budget>0&&left[x]>0&&left[y]>0){const n=z.slice(),m=left.slice();n[pick]=2;m[x]--;m[y]--;return get(n,budget-1,m);}
   return null;
  }
 };
 const found=get(state,extra,room.slice());if(!found)return {nodes};
 const ed=[],m=model(14);m.tm.forEach(([a,b,c],i)=>{if(word[i]==='1')ed.push(1<<(a+2)|1<<(b+2)|1<<(c+2));});
 for(let j=0;j<14;j++)if(j!==u&&j!==v)ed.push(3|1<<(j+2));
 for(let j=0;j<N;j++){const[x,y]=pairs[j],p=1<<(x+2)|1<<(y+2),c=found[j];
  if(!c||c===1||c===3)ed.push(p|1);if(c===-1||c===3)ed.push(p|2);}
 const w=new Set(ed),M=model(16);if(ed.length<333||w.size!==ed.length||ed.filter(t=>(t&3)===3).length!==12||M.quad.some(f=>f.every(i=>w.has(M.triples[i]))))throw Error('bad physical hit');
 return {nodes,edges:ed.sort((a,b)=>a-b)};
}
function oddCycle(o){
 const {pairs,u,v,A,B,E}=o,dup=new Set,blank=new Set,graph=Array.from({length:91},()=>[]);
 for(let j=0;j<91;j++){const[x,y]=pairs[j];if(x===u&&(A>>y&1)||y===u&&(A>>x&1)||x===v&&(B>>y&1)||y===v&&(B>>x&1))dup.add(j);}
 for(const t of E){const s=t.filter(i=>!dup.has(i));if(!s.length)throw Error('all three doubled');if(s.length===1)blank.add(s[0]);}
 if(o.extra||blank.size!==o.required)throw Error('inexact defect budget');
 for(const [idx,t]of E.entries())if(t.every(i=>!blank.has(i))){const s=t.filter(i=>!dup.has(i));if(s.length===2){graph[s[0]].push([s[1],idx]);graph[s[1]].push([s[0],idx]);}}
 const level=Array(91).fill(-1),parent=Array(91).fill(-1);
 for(let i=0;i<91;i++)if(level[i]<0){let queue=[i];level[i]=0;
  for(let head=0;head<queue.length;head++){const x=queue[head];for(const[y,t]of graph[x]){
   if(level[y]<0){level[y]=level[x]+1;parent[y]=x;queue.push(y);}else if((level[x]-level[y])%2===0){
    const l=[x],r=[y];while(l[l.length-1]!==r[r.length-1]){
      const a=l[l.length-1],b=r[r.length-1];if(level[a]>=level[b])l.push(parent[a]);else r.push(parent[b]);
    }
    const cycle=l.concat(r.slice(0,-1).reverse());if(cycle.length%2!==1||cycle.length<3||new Set(cycle).size!==cycle.length)throw Error('non-simple cycle');
    for(let k=0;k<cycle.length;k++)if(!graph[cycle[k]].some(t=>t[0]===cycle[(k+1)%cycle.length]))throw Error('cycle edge');
    return cycle;
   }
  }}
 }
 throw Error('opposition graph is bipartite');
}
module.exports={twoOutsiderFlags,defectFlags,doubleCheckFlags,colourTwoOut,oddCycle};
