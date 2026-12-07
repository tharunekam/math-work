// Compute forced pairs and minimum full degrees on the labelled old 17-set.
function requirements(k,w){
 const {n,triples,points,index,count,other}=k,all=(1<<n)-1,V=Array.from({length:n},(_,i)=>i),D=V.map(()=>0),mu=V.map(()=>new Uint8Array(n)),link=V.map(()=>new Uint32Array(n)),req=new Uint32Array(n),av=Uint32Array.from(V,i=>all^(1<<i));
 let e=0,c=0;for(let t=0;t<w.length;t++)if(w[t]){const[a,b,h]=points[t];e++;if(a===0&&b===1)c++;for(const x of[a,b,h])D[x]++;
 for(const[i,j,z]of[[a,b,h],[b,a,h],[a,h,b],[h,a,b],[b,h,a],[h,b,a]]){mu[i][j]++;link[i][j]|=1<<z;}}
 if(c!==12&&c!==13)throw Error('Unexpected degree');
 const type=V.map(i=>i<2?0:w[index[3|1<<i]]?1:2),min=type.map(t=>t===0?79:t===1?80:82),delta=484-e-(c===12?80:82);
 const base=V.map(i=>min[i]-D[i]),T=V.map(()=>new Int8Array(n)),T3=new Int8Array(w.length);
 const required=(i,j)=>{req[i]|=1<<j;req[j]|=1<<i;},forbid=(i,j)=>{av[i]&=~(1<<j);av[j]&=~(1<<i);};
 if(c===12)required(0,1);else forbid(0,1);
 for(let t=0;t<w.length;t++)if(!w[t]&&!other[t].some(f=>w[f[0]]&&w[f[1]]&&w[f[2]])){const[a,b,h]=points[t];required(a,b);required(a,h);required(b,h);}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let cap=335;if(i>=2&&j>=2){const nN=Number(type[i]===1)+Number(type[j]===1);cap=[329,332,334][nN];}T[i][j]=T[j][i]=484-cap-min[i]-min[j]+mu[i][j];}
 for(let z=0;z<w.length;z++){const[a,b,d]=points[z];if(w[z]){if((req[a]>>b&1)&&(req[a]>>d&1))forbid(b,d);if((req[b]>>a&1)&&(req[b]>>d&1))forbid(a,d);if((req[d]>>a&1)&&(req[d]>>b&1))forbid(a,b);}
 let cap=275;if(a>=2){const ns=(type[a]===1)+(type[b]===1)+(type[d]===1);cap=[265,269,275,275][ns];}
 T3[z]=484-cap-min[a]-min[b]-min[d]+mu[a][b]+mu[a][d]+mu[b][d]-w[z];}
 const floors=V.map(i=>Math.max(0,count[req[i]]-base[i])),ceilings=V.map(i=>count[av[i]]-base[i]),contradiction=delta<0||delta>3||V.some(i=>(req[i]&~av[i])||floors[i]>ceilings[i]);
 return {e,c,type,min,delta,base,T,T3,req,av,floors,ceilings,contradiction};
}
// Enumerate integral excess degrees. A profile fixes every new link row size.
// Pair and three-vertex deletion caps exclude or constrain individual graph edges.
function profileSieve(k,w,dat,solve=null) {
 const {n,triples,points,index,count}=k,V=Array.from({length:n},(_,i)=>i),{T,T3,req,av,base,floors,ceilings,delta}=dat,eps=floors.slice(),stats={profiles:0,pair:0,triangle:0,capacity:0,solves:0,truth:null,timeout:false};
 if(dat.contradiction)return stats;
 function test(){stats.profiles++;const ok=av.slice(),must=req.slice();
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){const spare=eps[i]+eps[j]-T[i][j];if(spare<0||(spare===0&&(must[i]>>j&1)))return false;if(spare===0){ok[i]&=~(1<<j);ok[j]&=~(1<<i);}}
  stats.pair++;const triBound=new Uint8Array(triples.length);
  for(let f=0;f<triples.length;f++){const[a,b,h]=points[f],s=Math.min(w[f]?2:3,eps[a]+eps[b]+eps[h]-T3[f]);const br=(must[a]>>b&1)+(must[a]>>h&1)+(must[b]>>h&1);
   if(br>s)return false;triBound[f]=s;if(s===br&&s<3){if(!(must[a]>>b&1)){ok[a]&=~(1<<b);ok[b]&=~(1<<a);}if(!(must[a]>>h&1)){ok[a]&=~(1<<h);ok[h]&=~(1<<a);}if(!(must[b]>>h&1)){ok[b]&=~(1<<h);ok[h]&=~(1<<b);}}
  }
  stats.triangle++;const goal=V.map(i=>base[i]+eps[i]);if(V.some(i=>count[ok[i]]<goal[i]))return false;stats.capacity++;if(solve){stats.solves++;const r=solve(k,goal,ok,must,triBound);stats.traversed=(stats.traversed||0)+r.nodes;if(r.truth){stats.truth={eps:eps.slice(),rows:r.truth};return true;}if(r.timeout){stats.timeout=true;return true;}}return false;}
  function split(i,left){if(i===n)return left===0&&test();const lo=floors[i],hi=Math.min(ceilings[i],lo+left);for(let d=lo;d<=hi;d++){eps[i]=d;if(split(i+1,left-(d-lo)))return true;}return false;}
  const mn=V.slice(2).reduce((s,i)=>s+floors[i],0);for(let S=delta+mn;S<=3;S++)for(let a=floors[0];a<=Math.min(8-S-floors[1],ceilings[0]);a++){const b=8-S-a;if(b>ceilings[1])continue;eps[0]=a;eps[1]=b;if(split(2,S-delta-mn))return stats;}return stats;
}
// Fix one undecided vertex row at a time. The remaining row totals and
// permitted pairs are updated for all triangles touching the chosen vertex.
function exactDegree(k,goal,av,req,triBound,limit=500000){const {n,points,count}=k,V=Array.from({length:n},(_,i)=>i),all=(1<<n)-1,twos=V.map(()=>new Uint32Array(n)),ones=V.map(()=>new Uint32Array(n)),res={nodes:0,truth:null,timeout:false};for(let t=0;t<points.length;t++)if(triBound[t]<3){const[a,b,h]=points[t];for(const[i,j,x]of[[a,b,h],[b,a,h],[a,h,b],[h,a,b],[b,h,a],[h,b,a]]){twos[i][j]|=1<<x;if(triBound[t]<=1)ones[i][j]|=1<<x;}}
 const Q=new Uint32Array(n);function dfs(left,avail,g,rq){if(++res.nodes>limit){res.timeout=true;return true;}if(!left){res.truth=Array.from(Q);return true;}let best=-1,cost=1e30;for(let z=left;z;z&=z-1){const x=31-Math.clz32(z&-z),must=rq[x]&left,may=avail[x]&left,d=count[may],m=count[must],want=g[x];if(want<m||want>d||(must&~may))return false;const t=Math.min(want-m,d-want);let combinations=1;for(let i=1;i<=t;i++)combinations=combinations*(d-m-i+1)/i;if(combinations<cost){best=x;cost=combinations;}}
 const x=best,bit=1<<x,next=left^bit,must=rq[x]&next,free=avail[x]&next&~must,want=g[x];for(let sub=free;;sub=(sub-1)&free){const picked=must|sub;if(count[picked]===want){const a=avail.slice(),h=g.slice();let good=true;for(let b=picked;b;b&=b-1){const j=31-Math.clz32(b&-b);if(ones[x][j]&picked){good=false;break;}const ban=(twos[x][j]&picked)|(ones[x][j]&next);if(ban&rq[j]){good=false;break;}a[j]&=~ban;for(let e=ban;e;e&=e-1)a[31-Math.clz32(e&-e)]&=~(1<<j);h[j]--;}if(good){const pre=Q[x];Q[x]|=picked;for(let b=picked;b;b&=b-1)Q[31-Math.clz32(b&-b)]|=bit;if(dfs(next,a,h,rq))return true;for(let b=picked;b;b&=b-1)Q[31-Math.clz32(b&-b)]^=bit;Q[x]=pre;}}if(!sub)break;}return false;}
 dfs(all,av,goal,req);return res;
}
function starFilter(k,w,dat,allowed) {
 const {n,index}=k,old=Array.from({length:n-2},(_,i)=>i+2),D=Array.from({length:16},()=>new Uint8Array(16));
 for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){const a=old[i],b=old[j];D[i][j]=D[j][i]=Number(Boolean(w[index[1|1<<a|1<<b]]&&w[index[2|1<<a|1<<b]]));}
 for(let i=0;i<15;i++){const a=old[i],can=Boolean((allowed[0]>>a&1)&&(allowed[1]>>a&1));if(can&&(dat.c===13||dat.type[a]===2))D[i][15]=D[15][i]=1;}
 const deg=D.map(row=>row.reduce((s,v)=>s+v,0)),total=deg.reduce((s,v)=>s+v,0)/2;if(total<16)return false;
 for(let i=0;i<16;i++){if(total-deg[i]<10)return false;for(let j=i+1;j<16;j++)if(total-deg[i]-deg[j]+D[i][j]<4)return false;}return true;
}
function restoreCertificate(K,k,w,rows){const x=new Uint8Array(K.triples.length);for(let i=0;i<x.length;i++){const[a,b,c]=K.points[i];x[i]=c===17?(rows[a]>>b)&1:w[k.index[1<<a|1<<b|1<<c]];}const e=x.reduce((s,y)=>s+y,0),c=x.reduce((s,y,i)=>s+((K.triples[i]&3)===3?y:0),0);if(e!==484||c!==13||x.some((y,i)=>y&&K.other[i].some(f=>f.every(j=>x[j]))))throw Error('Invalid full witness');return x;}
function scanSeventeen(words,first,last,exact=true,limit=500000){const k=lattice(17),K=lattice(18),receipts=[],sums={parents:0,oldReject:0,starReject:0,profiles:0,pair:0,triangle:0,capacity:0,solves:0,nodes:0,timeout:0};for(let i=first;i<last;i++){const w=words[i],dat=requirements(k,w);let r=null,tag='test';if(dat.contradiction){tag='initial';sums.oldReject++;}else if(!starFilter(k,w,dat,dat.av)){tag='star';sums.starReject++;}else{r=profileSieve(k,w,dat,exact?(...a)=>exactDegree(...a,limit):null);for(const key of ['profiles','pair','triangle','capacity','solves'])sums[key]+=r[key];sums.nodes+=r.traversed||0;if(r.timeout)sums.timeout++;}sums.parents++;receipts.push([i,dat.e,dat.c,tag,r?.profiles||0,r?.pair||0,r?.triangle||0,r?.capacity||0,r?.traversed||0,!!r?.timeout]);if(r?.truth)return {sums,receipts,witness:Array.from(restoreCertificate(K,k,w,r.truth.rows)),at:i,eps:r.truth.eps};}return {sums,receipts};}