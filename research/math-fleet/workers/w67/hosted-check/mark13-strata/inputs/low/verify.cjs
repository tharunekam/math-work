'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),z=require('node:zlib'),assert=require('node:assert/strict'),dir=__dirname;const read=p=>fs.readFileSync(path.join(dir,p)),raw=id=>cp.execFileSync('git',['cat-file','blob',id],{maxBuffer:16e6});
function prepare16(){const tri=[],idx=new Int16Array(65536).fill(-1),T=[];for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++){const m=1<<i|1<<j|1<<k;idx[m]=T.length;tri.push(m);T.push([i,j,k]);}return {T,tri,idx};}
function ordinaryFeature(k,W){const D=new Uint8Array(16),C=new Uint8Array(256),S=[];
 for(let j=0;j<560;j++)if(W[j]){const [a,b,c]=k.T[j];D[a]++;D[b]++;D[c]++;C[16*a+b]++;C[16*a+c]++;C[16*b+a]++;C[16*b+c]++;C[16*c+a]++;C[16*c+b]++;}
 for(let i=0;i<16;i++){const rows=[];for(let j=0;j<16;j++)if(i!==j)rows.push(16*D[j]+C[16*i+j]);rows.sort((a,b)=>a-b);S.push(String.fromCharCode(D[i],...rows));}
 const key=S.slice().sort().join('~');return {key,S,D,C,W};}
function ordinaryIso(k,X,Y){const perm=Array(16).fill(-1),used=new Uint8Array(16),groups=X.S.map(s=>{const l=[];for(let i=0;i<16;i++)if(Y.S[i]===s)l.push(i);return l;}),order=Array.from({length:16},(_,i)=>i).sort((a,b)=>groups[a].length-groups[b].length||a-b);if(groups.some(l=>!l.length))return false;
 function go(q){if(q===16)return true;const u=order[q];for(const v of groups[u]){if(used[v])continue;let yes=true;for(let a=0;a<q&&yes;a++){const i=order[a],j=perm[i];if(X.C[16*u+i]!==Y.C[16*v+j]){yes=false;break;}for(let b=0;b<a;b++){const h=order[b],z=perm[h];if(X.W[k.idx[(1<<u)|(1<<i)|(1<<h)]]!==Y.W[k.idx[(1<<v)|(1<<j)|(1<<z)]]){yes=false;break;}}}if(!yes)continue;perm[u]=v;used[v]=1;if(go(q+1))return true;used[v]=0;perm[u]=-1;}return false;}return go(0);}
function reduceOps(words,ops){const k=prepare16(),ws=words.map(w=>Uint8Array.from(w,c=>c==='1'?1:0)),buckets=new Map(),out=[],hashes=[],hist=[];let comparisons=0,maxBucket=0,maxBound=0;
 for(const [id,t,x,y]of ops){const W=ws[id].slice();W[t]=1;W[x]=W[y]=0;const F=ordinaryFeature(k,W),bucket=buckets.get(F.key)||[];
 let hit=-1;for(let i=0;i<bucket.length;i++){comparisons++;if(ordinaryIso(k,F,bucket[i].f)){hit=bucket[i].index;break;}}
 if(hit>=0){hist[hit]++;continue;}const index=out.length;hist.push(1);out.push([id,t,x,y]);bucket.push({f:F,index});buckets.set(F.key,bucket);maxBucket=Math.max(maxBucket,bucket.length);
 }return {ops:out,hist,stats:{labelled:ops.length,types:out.length,invariantBuckets:buckets.size,maxBucket,exactIsomorphismTests:comparisons}};}
function collapse15(high){const k=prepare16(),bin=high.map(w=>Uint8Array.from(w,c=>c==='1'?1:0)),buckets=new Map(),data=[],hist={},counts={};let comparisons=0;for(let id=0;id<high.length;id++){const W=bin[id];for(let p=0;p<16;p++){const v=1<<p,x=W.slice();let q=0;for(let j=0;j<560;j++){if(v&k.tri[j])x[j]=0;q+=x[j];}counts[q]=(counts[q]||0)+1;const F=ordinaryFeature(k,x),bucket=buckets.get(F.key)||[];let good=false;for(const a of bucket){comparisons++;if(ordinaryIso(k,F,a)){good=true;break;}}if(good)continue;buckets.set(F.key,[...bucket,F]);hist[q]=(hist[q]||0)+1;data.push([q,id,p]);}}return {data,hist,counts,comparisons};}
function parent15(w,z){
const V=Array.from({length:16},(_,i)=>i).filter(i=>i!==z),T=[],E=[],pairs=[],pmap=Array(225).fill(-1),degree=Array(15).fill(0);for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){pmap[15*i+j]=pmap[15*j+i]=pairs.length;pairs.push([i,j]);}
let pos=0;const F=new Uint8Array(32768);for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++){const t=w[pos++]==='1';if([a,b,c].includes(z))continue;const i=a-(a>z),j=b-(b>z),k=c-(c>z),m=1<<i|1<<j|1<<k,faces=[pmap[15*i+j],pmap[15*i+k],pmap[15*j+k]];T.push([i,j,k,m,faces]);if(t){F[m]=1;E.push(faces);degree[i]++;degree[j]++;degree[k]++;}}
const included=new Set();let num=0;for(const[i,j,k,m,faces]of T)if(!F[m]){let covered=false;for(let v=0;v<15;v++)if(!(m>>v&1)&&F[(1<<i)|(1<<j)|(1<<v)]&&F[(1<<i)|(1<<k)|(1<<v)]&&F[(1<<j)|(1<<k)|(1<<v)]){covered=true;break;}if(!covered){num++;for(const e of faces)included.add(e);}}return {V,T,E,pairs,pmap,degree,included:[...included],num,q:E.length,fac:F};
}
function fixedLink(p,maxNodes=5000000,collect=false){
 const n=15,lim=(1<<15)-1,pop=new Uint8Array(1<<15);for(let i=1;i<=lim;i++)pop[i]=1+pop[i&(i-1)];
 const w=new Uint16Array(n*n),req=new Uint16Array(n),stat={nodes:0,leaves:0,saturated:0,timeout:false,rows:[]};
 for(const [a,b,c,m,f]of p.T)if(p.fac[m]){w[n*a+b]|=1<<c;w[n*b+a]|=1<<c;w[n*a+c]|=1<<b;w[n*c+a]|=1<<b;w[n*b+c]|=1<<a;w[n*c+b]|=1<<a;}
 for(const k of p.included){const [a,b]=p.pairs[k];req[a]|=1<<b;req[b]|=1<<a;}
 const N=334-p.q,sig=10-(N-62),Q=new Uint16Array(n);
 function dfs(left,av,lower,debt,rem){if(++stat.nodes>maxNodes){stat.timeout=true;return;}if(!left){if(rem||debt)throw Error('overshoot');stat.leaves++;for(let a=0;a<n;a++)for(let b=0;b<a;b++)if(!(Q[a]>>b&1)&&!(w[n*a+b]&Q[a]&Q[b]))return;stat.saturated++;if(collect)stat.rows.push(Array.from(Q));return;}
 let pv=-1,dv=1e9,availableSum=0,mandatorySum=0,extraMin=0;for(let bs=left;bs;bs&=bs-1){const i=31-Math.clz32(bs&-bs),ps=av[i]&left,d=pop[ps],f=pop[req[i]&left],lo=Math.max(f,lower[i],0),hi=Math.min(d,lower[i]+debt,rem);if(lo>hi||(req[i]&left&~ps))return;availableSum+=d;mandatorySum+=lo;extraMin+=lo-lower[i];const score=(hi-lo)*5+Math.min(d-lo,hi-f)*3+d-f;if(score<dv){dv=score;pv=i;}}
 if(availableSum<2*rem||mandatorySum>2*rem||extraMin>debt)return;const b=1<<pv,rest=left^b,allowed=av[pv]&rest,required=req[pv]&rest,free=allowed^required,lo=Math.max(lower[pv],pop[required],0),hi=Math.min(pop[allowed],lower[pv]+debt,rem);for(let ss=free;;ss=(ss-1)&free){const picked=ss|required,d=pop[picked];if(d>=lo&&d<=hi){let bad=false;const next=av.slice(),low=lower.slice();for(let u=picked;u;u&=u-1){const j=31-Math.clz32(u&-u);const drop=w[n*pv+j]&picked;if(drop&req[j]){bad=true;break;}next[j]&=~drop;low[j]--;}if(!bad){const prev=Q[pv];Q[pv]|=picked;for(let u=picked;u;u&=u-1)Q[31-Math.clz32(u&-u)]|=b;dfs(rest,next,low,debt-(d-lower[pv]),rem-d);for(let u=picked;u;u&=u-1)Q[31-Math.clz32(u&-u)]^=b;Q[pv]=prev;if(stat.timeout)return;}}if(!ss)break;}
 }
 dfs(lim,Uint16Array.from({length:n},(_,i)=>lim^(1<<i)),p.degree.map(x=>62-x),sig,N);return stat;
}
function missingLink(P,limit=5000000,save=false){
const n=15,all=32767,pc=new Uint8Array(32768),verts=Array.from({length:n},(_,i)=>i),op=Array(n).fill(0),blocks=verts.map(()=>new Uint16Array(n));for(let x=1;x<=all;x++)pc[x]=1+pc[x&(x-1)];
for(const[i,j,k,m]of P.T)if(P.fac[m]){blocks[i][j]|=1<<k;blocks[j][i]|=1<<k;blocks[i][k]|=1<<j;blocks[k][i]|=1<<j;blocks[j][k]|=1<<i;blocks[k][j]|=1<<i;}
for(const e of P.included){const[a,b]=P.pairs[e];op[a]|=1<<b;op[b]|=1<<a;}const result={nodes:0,feasible:0,saturated:0,timeout:false,rows:[]},Y=Array(n).fill(0),choose=Array.from({length:n+1},()=>Array(n+1).fill(0));for(let i=0;i<=n;i++){choose[i][0]=choose[i][i]=1;for(let j=1;j<i;j++)choose[i][j]=choose[i-1][j]+choose[i-1][j-1];}
function visit(U,forced,caps,remaining){if(++result.nodes>limit){result.timeout=true;return;}
 if(!U){if(remaining)throw Error('unfilled');result.feasible++;const G=Y.map((y,i)=>all&~(y|1<<i));for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(Y[i]>>j&1&&!(blocks[i][j]&G[i]&G[j]))return;result.saturated++;if(save)result.rows.push(G);return;}
 let lowSum=0,hiSum=0,best=-1,width=1e50;const pairs=pc[U]*(pc[U]-1)/2;
 for(const i of verts)if(U>>i&1){const req=forced[i]&U,allowed=U&~(1<<i|op[i]),a=pc[req],b=Math.min(pc[allowed],caps[i],remaining);if((req&~allowed)||a>b)return;lowSum+=a;hiSum+=b;}
 if(2*remaining<lowSum||2*remaining>hiSum)return;
 for(const i of verts)if(U>>i&1){const req=forced[i]&U,allowed=U&~(1<<i|op[i]),a=pc[req],b=Math.min(pc[allowed],caps[i],remaining),lo=Math.max(a,2*remaining-hiSum+b),ex=pc[allowed^req];let cost=0;for(let c=lo;c<=b;c++)cost+=choose[ex][c-a];if(!cost)return;if(cost<width||(cost===width&&i>best)){width=cost;best=i;}}
 const v=best,bit=1<<v,sub=U^bit,req=forced[v]&sub,free=sub&~(req|op[v]),a=pc[req],b=Math.min(a+pc[free],caps[v],remaining),lo=Math.max(a,2*remaining-hiSum+b);
 for(let mask=free;;mask=(mask-1)&free){const miss=req|mask,d=pc[miss];if(d>=lo&&d<=b){const chosen=sub^miss,fo=forced.slice(),ca=caps.slice();let valid=true;
  for(let s=chosen;s;s&=s-1){const j=31-Math.clz32(s&-s),must=blocks[v][j]&chosen;if(must&op[j]){valid=false;break;}fo[j]|=must;}
  if(valid){for(let s=miss;s;s&=s-1){const j=31-Math.clz32(s&-s);ca[j]--;Y[j]|=bit;}const pre=Y[v];Y[v]|=miss;visit(sub,fo,ca,remaining-d);Y[v]=pre;for(let s=miss;s;s&=s-1)Y[31-Math.clz32(s&-s)]^=bit;if(result.timeout)return;}}
  if(!mask)break;}
}
visit(all,Array(n).fill(0),P.degree.map(d=>d-48),P.q-229);return result;
}
function reduceLinks(base,ws,rows){const k=prepare16(),sw=ws,decode=id=>Uint8Array.from({length:560},(_,j)=>sw[id*70+(j>>3)]>>(j&7)&1),V=Array.from({length:16},(_,i)=>i),baseN=base.length/70,words=[],buckets=new Map(),ops=[],hist={};
const pack=W=>{const p=new Uint8Array(70);for(let i=0;i<560;i++)if(W[i])p[i>>3]|=1<<(i&7);return p;},unpack=p=>Uint8Array.from({length:560},(_,k)=>p[k>>3]>>(k&7)&1);
for(let i=0;i<baseN;i++){const p=base.subarray(70*i,70*(i+1));words.push(p);const f=ordinaryFeature(k,unpack(p)),b=buckets.get(f.key)||[];b.push(i);buckets.set(f.key,b);}
const tet=k.tri.map(m=>V.filter(z=>!(m>>z&1)).map(z=>V.filter(i=>m>>i&1).map(i=>k.idx[m^1<<i^1<<z])));
 for(const [q,id,z,G]of rows){const S=hist[q]||={labelled:0,known:0,duplicate:0,new:0};S.labelled++;const v=V.filter(i=>i!==z),W=decode(id);for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)W[k.idx[(1<<z)|(1<<v[a])|(1<<v[b])]]=(G[a]>>b)&1;const f=ordinaryFeature(k,W);if(f.D.some(d=>d<62)||f.D.reduce((s,d)=>s+d,0)!==1002)throw Error('degree');for(let i=0;i<560;i++){const blocked=tet[i].some(x=>W[x[0]]&&W[x[1]]&&W[x[2]]);if(Boolean(W[i])===blocked)throw Error('tet/unsaturated');}
 const b=buckets.get(f.key)||[];let hit=-1;for(const j of b)if(ordinaryIso(k,f,ordinaryFeature(k,unpack(words[j])))){hit=j;break;}if(hit<0){ops.push([q,id,z,G]);b.push(words.length);buckets.set(f.key,b);words.push(pack(W));S.new++;}else if(hit<baseN)S.known++;else S.duplicate++;}
const raw=new Uint8Array(ops.length*70);for(let i=baseN;i<words.length;i++)raw.set(words[i],(i-baseN)*70);return {hist,ops,packed:raw};}
function neutralLayer(basePacked,start,count){
const k=prepare16(),V=Array.from({length:16},(_,i)=>i),words=[],moves=[],buckets=new Map(),baseCount=basePacked.length/70;
const qs=k.tri.map(m=>V.filter(z=>!(m>>z&1)).map(z=>V.filter(i=>m>>i&1).map(i=>k.idx[m^1<<i^1<<z])));
const pack=W=>{const v=new Uint8Array(70);for(let i=0;i<560;i++)if(W[i])v[i>>3]|=1<<(i&7);return v;},unpack=p=>{const w=new Uint8Array(560);for(let j=0;j<560;j++)w[j]=p[j>>3]>>(j&7)&1;return w;};const stats={baseCount,frontier:count,oneBlocker:0,labelled:0,augmentable:0,saturated:0,old:0,duplicate:0,new:0,hashBucket:0,isoTests:0};
for(let i=0;i<baseCount;i++){const p=basePacked.subarray(70*i,70*(i+1));words.push(p);let F=ordinaryFeature(k,unpack(p));const b=buckets.get(F.key)||[];if(b.length&&b.some(j=>ordinaryIso(k,F,ordinaryFeature(k,unpack(words[j])))))throw Error("duplicate input class");b.push(i);buckets.set(F.key,b);}
for(let id=start;id<start+count;id++){const W=unpack(words[id]),one=[],which=Array.from({length:560},()=>[]);for(let t=0;t<560;t++)if(!W[t]){let hit=0,block;for(const a of qs[t])if(W[a[0]]&&W[a[1]]&&W[a[2]]){if(++hit>1)break;block=a;}if(!hit)throw Error("unsaturated input");if(hit===1){one.push([t,block]);for(const v of block)which[v].push(t);}}stats.oneBlocker+=one.length;
 for(const [t,block]of one)for(const x of block){stats.labelled++;W[t]=1;W[x]=0;let aug=false;
 for(const e of which[x])if(e!==t&&!qs[e].some(a=>W[a[0]]&&W[a[1]]&&W[a[2]])){aug=true;break;}
 if(aug){stats.augmentable++;W[t]=0;W[x]=1;continue;}stats.saturated++;const F=ordinaryFeature(k,W),b=buckets.get(F.key)||[];let hit=-1;for(const h of b){stats.isoTests++;if(ordinaryIso(k,F,ordinaryFeature(k,unpack(words[h])))){hit=h;break;}}if(hit<0){moves.push([id,t,x]);b.push(words.length);buckets.set(F.key,b);words.push(pack(W));stats.new++;stats.hashBucket=Math.max(stats.hashBucket,b.length);}else if(hit<baseCount)stats.old++;else stats.duplicate++;W[t]=0;W[x]=1;
 }}
const out=new Uint8Array(70*moves.length);for(let i=0;i<moves.length;i++)out.set(words[baseCount+i],70*i);
return {stats,moves,packed:out};}
function unpackWords(r,start,len){const w=[];for(let row=start;row<start+len;row++){let s='';for(const b of r.subarray(row*70,row*70+70))for(let j=0;j<8;j++)s+=b>>j&1;w.push(s);}return w;}
function run334(words,first,stop,F){const stats={bases:0,outsiders:0,coarse:0,coverNodes:0,coverLeaves:0,colCalls:0,colNodes:0,satCalls:0,satNodes:0,timedout:0,success:0},detail=[],pending=[];
for(let idx=first;idx<stop;idx++){const m=F.markModel(16,words[idx-first]);let subtotal=[0,0,0,0,0,0,0,0];for(let t=0;t<m.triples.length;t++){stats.outsiders++;const flag=F.fastFlag(m,m.triples[t],true);if(!flag)continue;subtotal[0]++;
 let tout=false,success=false;const result=F.checkCover(flag,{hered:true,level:2,limit:300000,terminal:(f,B)=>{subtotal[3]++;
 const c=F.colouredSpokes(f,B,true,150000,(g,r,h)=>{subtotal[5]++;const z=F.colourNN(g,r,h,150000);subtotal[6]+=z.nodes;return z;});subtotal[4]+=c.nodes;
 if(c.timeout){tout=true;return true;}if(c.accept){success=true;pending.push({idx,t,flag:flag.oo,col:c});return true;}return false;}});
 subtotal[1]+=result.nodes;subtotal[2]+=result.leaves;if(result.timeout||tout){subtotal[7]++;pending.push({idx,t,timeout:true});}if(success)stats.success++;
 }
 for(const [j,k]of['coarse','coverNodes','coverLeaves','colCalls','colNodes','satCalls','satNodes','timedout'].entries())stats[k]+=subtotal[j];
 stats.bases++;detail.push(subtotal);}return {first,stop,stats,detail,pending};}
function makeKernel(){function markModel(n,word){
 const V=Array.from({length:n},(_,i)=>i),triples=[],fac=new Uint8Array(1<<n),degree=V.map(()=>0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   if(word[triples.length]==='1'){fac[1<<i|1<<j|1<<k]=1;for(const v of[i,j,k])degree[v]++;}triples.push([i,j,k]);
 }
 return {V,triples,fac,degree,q:degree.reduce((a,b)=>a+b,0)/3};
}
function flagModel(M,oo){const {V,fac,degree,q}=M,N=V.filter(i=>!oo.includes(i)),S=q-331;
 const nn=N.map(i=>N.map(j=>i===j?0:oo.reduce((s,z,k)=>s|(fac[1<<i|1<<j|1<<z]<<k),0)));
 const pp=[[0,1],[0,2],[1,2]],pair=pp.map(([a,b])=>1<<a|1<<b);
 const no=pp.map(([a,b])=>N.map(i=>fac[1<<i|1<<oo[a]|1<<oo[b]]));
 let d=0;for(let t=0;t<N.length;t++)for(let j=0;j<t;j++)for(let k=0;k<j;k++)d+=fac[1<<N[t]|1<<N[j]|1<<N[k]];
 const b=no.flat().reduce((s,x)=>s+x,0),ooo=fac[oo.reduce((s,v)=>s|1<<v,0)],cap=d-b-2*ooo-147+S;
 const inside=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++)if(fac[1<<N[i]|1<<N[j]|1<<N[k]])inside.push([i,j,k]);return {q,N,oo,nn,no,pp,pair,d,b,ooo,cap,inside,delta:N.map(v=>degree[v]-61),mu:oo.map(v=>degree[v])};
}
function checkCover(M,opt={}){const {q,nn,no,pp,pair,cap,delta,mu,ooo}=M,hered=!!opt.hered,level=opt.level||1,limit=opt.limit||2000000;
 const R=13,pc=[0,1,1,2,1,2,2,3],caph=cap+(hered?1:0),values=Array(R).fill(-1),holes=Array(R).fill(0),stat={nodes:0,leaves:0,feasible:false,timeout:false},bits=Array.from({length:R},(_,i)=>1<<i);
 if(delta.some(v=>v<0)||caph<0)return stat;
 const domain=delta.map(a=>Array.from({length:8},(_,b)=>b).filter(b=>pc[b]<=a).sort((a,b)=>pc[b]-pc[a]||a-b));
 function complete(hh){
  if(level===1)return mu.every((old,z)=>values.reduce((a,b)=>a+Number(!(b>>z&1)),0)>=65-old);
  let total=0;const by=[0,0,0],both=Array(3).fill(0),maxCOO=Array(3).fill(0);
  for(let i=0;i<R;i++){total+=pc[values[i]];for(let z=0;z<3;z++)by[z]+=(values[i]>>z)&1;}
  for(let t=0;t<3;t++){for(let i=0;i<R;i++)if(no[t][i]&&!(pair[t]&values[i]))both[t]++;
    maxCOO[t]=hered?Math.max(0,2-both[t]):(both[t]?0:2);}
  let upper=maxCOO.reduce((a,b)=>a+b,0);if(!hered&&ooo)upper=Math.min(upper,4);
  if(q+169-total-hh+upper<484)return false;
  for(let z=0;z<3;z++)if(mu[z]+26-by[z]+maxCOO.reduce((s,v,t)=>s+(pair[t]>>z&1?v:0),0)<82)return false;
  if(opt.terminal&&!opt.terminal(M,values.slice(),hh))return false;return true;
 }
 function recurse(left,hh){
  if(++stat.nodes>limit){stat.timeout=true;return true;}if(!left){stat.leaves++;if(complete(hh)){stat.feasible=true;stat.B=values.slice();return true;}return false;}
  let pivot=-1,cb=null,globLow=0;const fixed=[],mins=Array(R).fill(0);
  for(let i=0;i<R;i++)if(values[i]>=0)fixed.push(i);
  for(let i=0;i<R;i++)if(left&bits[i]){
    let best=15,all=-1;const opts=[];
    for(const b of domain[i]){let cost=0,req=0;for(const j of fixed)if(nn[i][j]&~(b|values[j])){cost++;req|=bits[j];if(holes[j]+pc[values[j]]>=delta[j]){cost=100;break;}}
      if(pc[b]+cost>delta[i]||hh+cost>caph)continue;opts.push([b,req,cost]);all&=req;best=Math.min(best,cost);}
    if(!opts.length)return false;globLow+=best;
    for(const j of fixed)if(all&bits[j])mins[j]++;
    if(cb===null||opts.length<cb.length){pivot=i;cb=opts;}
  }
  if(hh+globLow>caph||fixed.some(j=>holes[j]+pc[values[j]]+mins[j]>delta[j]))return false;
  for(const [b,req,cost] of cb){values[pivot]=b;holes[pivot]=cost;for(const j of fixed)if(req&bits[j])holes[j]++;
   if(recurse(left^bits[pivot],hh+cost))return true;
   for(const j of fixed)if(req&bits[j])holes[j]--;holes[pivot]=0;values[pivot]=-1;}
  return false;
 }
 recurse((1<<R)-1,0);return stat;
}
function colouredSpokes(flag,B,hered,limit=150000,terminal=null){
 const {q,nn,no,ooo,pp,pair,delta,mu}=flag,R=13,base=Array(R).fill(0),dom=Array.from({length:R},()=>[]),cm=Array.from({length:R},()=>Array(R).fill(false));
 const pc=[0,1,1,2,1,2,2,3],cols=[0,1,1,2],M=Array(R).fill(null);
 let h0=0,sumB=B.reduce((s,x)=>s+pc[x],0);
 for(let i=0;i<R;i++){for(let j=0;j<i;j++){if(nn[i][j]&~(B[i]|B[j])){base[i]++;base[j]++;h0++;cm[i][j]=cm[j][i]=true;}}
  for(let t=0;t<64;t++){let rb=0,bb=0,z=0,mask=0;for(let k=0;k<3;k++){const a=t>>(2*k)&3;rb|=(a&1)<<k;bb|=(a>>1)<<k;if(a!==3)mask|=1<<k;if(a===0)z++;}if(mask===B[i])dom[i].push({rb,bb,z,t});}}
 const slack=delta.map((d,i)=>d-pc[B[i]]-base[i]);const g=q+169-sumB-h0-484,stat={nodes:0,timeout:false,accept:false};
 if(slack.some(x=>x<0)||g+6<0)return stat;
 function shared(i,k){const row=M[i],mask=pair[k];if(!row)return B[i]&mask?0:3;return (((row.rb&mask)===mask)?1:0)|(((row.bb&mask)===mask)?2:0);}
 function ooBound(){ const losses=[],hits=[]; const sp=Array(3).fill(0);for(let i=0;i<R;i++)for(let z=0;z<3;z++)sp[z]+=M[i]?((M[i].rb>>z)&1)+((M[i].bb>>z)&1):(B[i]>>z&1?1:2);
  const choices=[];for(let k=0;k<3;k++){const counts=[0,0,0,0];for(let i=0;i<R;i++)if(no[k][i])counts[shared(i,k)]++;
   const c=[],lossesK=[],hitsK=[];for(let x=0;x<4;x++){const loss=(x&1?counts[1]:0)+(x&2?counts[2]:0)+(x?counts[3]:0);lossesK[x]=loss;hitsK[x]=Array.from({length:R},(_,i)=>Number(no[k][i]&&((shared(i,k)&x)!==0)));c[x]=!hered&&loss?-1000:cols[x]-loss;}choices.push(c);losses.push(lossesK);hits.push(hitsK);}
  let top=-1000;for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
   const extra=ooo&&(a&b&c)?1:0;if(!hered&&extra)continue;const l=[a,b,c];if(losses[0][a]+losses[1][b]+losses[2][c]+extra>q-331)continue;if(mu.some((d,z)=>d+sp[z]-extra+choices.reduce((s,v,k)=>s+(pair[k]>>z&1?v[l[k]]:0),0)<82))continue;if(M.some((v,i)=>used[i]+(v?.z||0)+hits[0][a][i]+hits[1][b][i]+hits[2][c][i]>slack[i]))continue;top=Math.max(top,choices[0][a]+choices[1][b]+choices[2][c]-extra);}
  return top;
 }
 function hole(i,j,X,Y){const ms=nn[i][j];return !cm[i][j]&&((ms&X.rb&Y.rb)!==0)&&((ms&X.bb&Y.bb)!==0);}
 const used=Array(R).fill(0);
 function visit(left,charge){
  if(++stat.nodes>limit){stat.timeout=true;return true;}
  const budget=g+ooBound()-charge;if(budget<0)return false;
  if(!left){const A=M.map(v=>v.t);if(terminal){const result=terminal(flag,A,hered);stat.nnNodes=(stat.nnNodes||0)+result.nodes;if(result.timeout){stat.timeout=true;return true;}if(!result.accept)return false;stat.nn=result.sol;}stat.accept=true;stat.assignment=A;return true;}
  let pivot=-1,opts=null,least=0;
  for(let i=0;i<R;i++)if(left>>i&1){let cand=[],lo=30;
   for(const X of dom[i]){let ct=X.z,mask=0;for(let j=0;j<R;j++)if(M[j]&&hole(i,j,X,M[j])){if(used[j]+M[j].z>=slack[j]){ct=100;break;}ct++;mask|=1<<j;}
    if(ct>budget||ct>slack[i])continue;cand.push([X,mask,ct]);lo=Math.min(lo,ct);}
   if(!cand.length)return false;least+=lo;if(!opts||opts.length>cand.length){pivot=i;opts=cand;}}
  if(least>budget)return false;opts.sort((a,b)=>a[2]-b[2]);for(const [X,mask,ct] of opts){used[pivot]=ct-X.z;for(let j=0;j<R;j++)if(mask>>j&1)used[j]++;M[pivot]=X;
   if(visit(left^1<<pivot,charge+ct))return true;M[pivot]=null;for(let j=0;j<R;j++)if(mask>>j&1)used[j]--;used[pivot]=0;}
  return false;
 }visit((1<<R)-1,0);return stat;
}
function colourNN(flag,rows,hered,cutoff=200000){const {N,oo,nn,no,pp,pair,delta,mu,q,ooo,inside}=flag,R=13;
 const bits=x=>(x&1)+(x>>1&1),st=rows.map(t=>[t&3,t>>2&3,t>>4&3]),sp=st.map(r=>r.reduce((s,x)=>s+bits(x),0));const scoreSp=sp.reduce((a,b)=>a+b,0),sumOutside=[0,1,2].map(z=>st.reduce((s,r)=>s+bits(r[z]),0));
 let hs=[],P=[],pidx=Array.from({length:R},()=>Array(R).fill(-1));for(let i=0;i<R;i++)for(let j=i+1;j<R;j++){let mask=3;for(let z=0;z<3;z++)if(nn[i][j]>>z&1)mask&=~(st[i][z]&st[j][z]);pidx[i][j]=pidx[j][i]=P.length;P.push([i,j]);hs.push(mask);}
 const prep=inside.map(([i,j,k])=>[pidx[i][j],pidx[i][k],pidx[j][k]]);
 let nodes=0;const ans={tested:0,accept:false,timeout:false};
 for(let all=0;all<64;all++){const pairCols=[all&3,all>>2&3,all>>4&3],lossI=Array(R).fill(0),lossO=Array(3).fill(0),del=[];let loss3=Number(ooo&&(pairCols[0]&pairCols[1]&pairCols[2])!==0);if(loss3)del.push(oo.slice());for(let k=0;k<3;k++){const [u,v]=pp[k];for(let i=0;i<R;i++)if(no[k][i]&&(pairCols[k]&st[i][u]&st[i][v])){lossI[i]++;lossO[u]++;lossO[v]++;del.push([N[i],oo[u],oo[v]]);}}
  if(del.length>q-331||!hered&&del.length)continue;
  if(mu.some((v,z)=>v+sumOutside[z]+pairCols.reduce((s,C,t)=>s+(pair[t]>>z&1?bits(C):0),0)-lossO[z]-loss3<82))continue;
  const hcap=q-del.length+13+scoreSp+pairCols.reduce((s,x)=>s+bits(x),0)+78-484,room=delta.map((v,i)=>v+sp[i]-6-lossI[i]);
  if(hcap<0||room.some(x=>x<0))continue;const F=hs.map(x=>x|4);ans.tested++;
  function dfs(a){
   if(++nodes>cutoff){ans.timeout=true;return true;}
   for(;;){let changed=false,H=0,inc=Array(R).fill(0);for(let x=0;x<78;x++)if(a[x]===4){H++;inc[P[x][0]]++;inc[P[x][1]]++;}if(H>hcap||inc.some((c,i)=>c>room[i]))return false;
    for(let x=0;x<78;x++)if(a[x]!==4&&(a[x]&4)&&(H===hcap||inc[P[x][0]]===room[P[x][0]]||inc[P[x][1]]===room[P[x][1]])){a[x]&=3;changed=true;}
    for(const tr of prep)for(const col of [1,2]){let f=0,unk=-1;for(const x of tr)if(a[x]===col)f++;else if(a[x]&col)unk=x;if(f===3)return false;if(f===2&&unk!==-1){a[unk]&=~col;if(!a[unk])return false;changed=true;}}
    if(!changed)break;
   }
   let p=-1,max=-1,weight=Array(78).fill(0);for(const tr of prep)for(const col of [1,2])if(tr.every(x=>a[x]&col)){let k=tr.filter(x=>a[x]===col).length;for(const x of tr)weight[x]+=k?3:1;}
   for(let x=0;x<78;x++)if(a[x]&(a[x]-1)){const v=weight[x]+20*Number(!(a[x]&4));if(v>max){p=x;max=v;}}
   if(p<0){ans.accept=true;ans.sol={nnstate:a.map(Number),oo:pairCols.slice(),spoke:rows.slice(),removed:del};return true;}
   for(const col of [1,2,4])if(a[p]&col){const b=a.slice();b[p]=col;if(dfs(b))return true;}return false;
  }
  if(dfs(F))break;
 }ans.nodes=nodes;return ans;
}
function fastFlag(M,oo,hered){const {fac,degree,q}=M,V=M.V,mask=oo.reduce((s,j)=>s|1<<j,0),N=V.filter(v=>!(mask>>v&1)),cap=2*q-478-oo.reduce((s,i)=>s+degree[i],0),delta=N.map(i=>degree[i]-61);if(cap+(hered?1:0)<0||delta.some(x=>x<0))return null;const [u,v,w]=oo.map(x=>1<<x),nn=N.map(i=>{const p=1<<i;return N.map(j=>{const m=p|1<<j;return j===i?0:fac[m|u]|(fac[m|v]<<1)|(fac[m|w]<<2);});}),pp=[[0,1],[0,2],[1,2]],pair=[3,5,6],no=[u|v,u|w,v|w].map(p=>N.map(i=>fac[p|1<<i]));
return {q,N,oo,nn,no,pp,pair,ooo:fac[mask],cap,delta,mu:oo.map(v=>degree[v]),get inside(){const t=[];for(let i=0;i<13;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(fac[1<<N[i]|1<<N[j]|1<<N[k]])t.push([i,j,k]);return t;}};
};return {markModel,checkCover,colouredSpokes,colourNN,fastFlag}}
function classify272(sources,seedWords,seed,lo=0,hi=10000000){
const k=prepare16(),n=sources.length/70,groups=new Map(),records=[],hits=[0,0,0],keyD={};
function feature(w,z){const x=w.slice(),m=1<<z;for(let i=0;i<560;i++)if(k.tri[i]&m)x[i]=0;return ordinaryFeature(k,x);}
for(const[q,id,z]of seed)if(q===272){const f=feature(Uint8Array.from(seedWords[id],v=>v==='1'?1:0),z),b=groups.get(f.key)||[];b.push([f,-1]);groups.set(f.key,b);}
for(let row=lo;row<n&&row<hi;row++){const x=Uint8Array.from({length:560},(_,i)=>sources[row*70+(i>>3)]>>(i&7)&1),d=new Uint8Array(16);for(let i=0;i<560;i++)if(x[i])for(const v of k.T[i])d[v]++;if(Math.min(...d)<62)continue;for(let v=0;v<16;v++)if(d[v]===62){hits[0]++;const f=feature(x,v),b=groups.get(f.key)||[];let dup=null;for(const [h,id]of b)if(ordinaryIso(k,f,h)){dup=id;break;}if(dup!==null){hits[dup===-1?1:2]++;continue;}b.push([f,records.length]);groups.set(f.key,b);records.push([272,row,v]);}}
return {n,lo,hi,records,hits};}
function scan(base,keys,first,stop){const receipts=[],rows=[];let cached=-1,word=null;for(let i=first;i<stop;i++){const[q,id,z]=keys[i];if(id!==cached){word=unpackWords(base,id,1)[0];cached=id;}const P=parent15(word,z);if(P.q!==q)throw Error('wrong card');const A=fixedLink(P,10000000,true),B=missingLink(P,10000000,true);if(A.timeout||B.timeout||A.leaves!==B.feasible)throw Error('incomplete restore');const u=A.rows.map(t=>t.join(',')).sort(),v=B.rows.map(t=>t.join(',')).sort();if(u.length!==v.length||u.some((s,i)=>s!==v[i]))throw Error('two-cover disagreement');receipts.push([q,id,z,A.nodes,B.nodes,A.leaves,A.saturated]);for(const G of A.rows)rows.push([q,id,z,G]);}return {first,stop,receipts,rows};}

const opts=JSON.parse(read('inputs.json')),keys=JSON.parse(read('parents.json')),base=Buffer.concat(opts.prior.map(raw)),extra=read('secondary-30.bin'),all=Buffer.concat([base,extra]),N=base.length/70;
assert.equal(N,34556);assert.equal(extra.length,2100);assert.equal(keys.length,10828);
if(process.argv[2]==='--part'){const first=Number(process.argv[3]),stop=Number(process.argv[4]);assert.ok(Number.isInteger(first)&&Number.isInteger(stop)&&0<=first&&first<stop&&stop<=keys.length);const x=scan(base,keys,first,stop);fs.writeFileSync(process.argv[5],z.gzipSync(JSON.stringify(x)));console.log(JSON.stringify({first,stop,receipts:x.receipts.length,saturated:x.rows.length}));}else{
const old=unpackWords(z.gunzipSync(raw(opts.e335)),0,958),seed=collapse15(old),parents=classify272(all,old,seed.data);assert.deepEqual(parents.records.slice(0,10828),keys);assert.equal(parents.records.length,10873);assert.deepEqual(parents.hits,[33296,7291,15132]);
let batches;if(process.argv[2]==='--collect'){const input=process.argv[3];batches=fs.readdirSync(input).filter(s=>s.startsWith('part-')&&(s.endsWith('.json')||s.endsWith('.json.gz'))).map(s=>{const b=fs.readFileSync(path.join(input,s));return JSON.parse(s.endsWith('.gz')?z.gunzipSync(b):b);}).sort((a,b)=>a.first-b.first);let stop=0;for(const b of batches){assert.equal(b.first,stop);assert.equal(b.receipts.length,b.stop-b.first);stop=b.stop;}assert.equal(stop,10828);}else{assert.equal(process.argv.length,2);batches=[scan(base,keys,0,10828)];}
const rows=batches.flatMap(s=>s.rows),receipts=batches.flatMap(s=>s.receipts);assert.deepEqual(receipts.map(s=>s.slice(0,3)),keys);assert.equal(rows.length,31781);const sums=receipts.reduce((a,s)=>a.map((v,i)=>v+s[i+3]),[0,0,0,0]);assert.equal(sums[0],577500757);assert.deepEqual([0,1,2,3].map(x=>receipts.slice(2707*x,2707*(x+1)).reduce((s,t)=>s+t[6],0)),[9428,7298,8251,6804]);
const first=reduceLinks(base,base,rows);assert.equal(first.ops.length,30);assert.deepEqual(Buffer.from(first.packed),extra);const later=scan(all,parents.records,10828,10873);assert.equal(later.rows.length,123);const check=reduceLinks(all,all,later.rows);assert.equal(check.ops.length,0);assert.equal(check.hist[272].known,123);
const neutral=neutralLayer(all,N,30);assert.deepEqual([neutral.stats.oneBlocker,neutral.stats.labelled,neutral.stats.saturated,neutral.stats.old,neutral.stats.new],[34,102,102,102,0]);const K=makeKernel(),test=run334(unpackWords(extra,0,30),0,30,K);assert.deepEqual(test.pending,[]);assert.deepEqual([test.stats.bases,test.stats.outsiders,test.stats.coverNodes,test.stats.coverLeaves,test.stats.success],[30,16800,99056,0,0]);console.log(JSON.stringify({sums,ordinary:first.hist,additionalParents:later.receipts.length,additionalChildren:later.rows.length,neutrals:neutral.stats,markedRestorations:test.stats}));}
