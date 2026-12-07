'use strict';
const fs=require('node:fs'),path=require('node:path'),cp=require('node:child_process'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const blob=h=>cp.execFileSync('git',['cat-file','blob',h],{maxBuffer:15000000});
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
function unpackWords(r,start,len){const w=[];for(let row=start;row<start+len;row++){let s='';for(const b of r.subarray(row*70,row*70+70))for(let j=0;j<8;j++)s+=b>>j&1;w.push(s);}return w;}
function collapse15(high){const k=prepare16(),bin=high.map(w=>Uint8Array.from(w,c=>c==='1'?1:0)),buckets=new Map(),data=[],hist={},counts={};let comparisons=0;for(let id=0;id<high.length;id++){const W=bin[id];for(let p=0;p<16;p++){const v=1<<p,x=W.slice();let q=0;for(let j=0;j<560;j++){if(v&k.tri[j])x[j]=0;q+=x[j];}counts[q]=(counts[q]||0)+1;const F=ordinaryFeature(k,x),bucket=buckets.get(F.key)||[];let good=false;for(const a of bucket){comparisons++;if(ordinaryIso(k,F,a)){good=true;break;}}if(good)continue;buckets.set(F.key,[...bucket,F]);hist[q]=(hist[q]||0)+1;data.push([q,id,p]);}}return {data,hist,counts,comparisons};}
function classify272(sources,seedWords,seed,lo=0,hi=10000000){
const k=prepare16(),n=sources.length/70,groups=new Map(),records=[],hits=[0,0,0],keyD={};
function feature(w,z){const x=w.slice(),m=1<<z;for(let i=0;i<560;i++)if(k.tri[i]&m)x[i]=0;return ordinaryFeature(k,x);}
for(const[q,id,z]of seed)if(q===272){const f=feature(Uint8Array.from(seedWords[id],v=>v==='1'?1:0),z),b=groups.get(f.key)||[];b.push([f,-1]);groups.set(f.key,b);}
for(let row=lo;row<n&&row<hi;row++){const x=Uint8Array.from({length:560},(_,i)=>sources[row*70+(i>>3)]>>(i&7)&1),d=new Uint8Array(16);for(let i=0;i<560;i++)if(x[i])for(const v of k.T[i])d[v]++;if(Math.min(...d)<62)continue;for(let v=0;v<16;v++)if(d[v]===62){hits[0]++;const f=feature(x,v),b=groups.get(f.key)||[];let dup=null;for(const [h,id]of b)if(ordinaryIso(k,f,h)){dup=id;break;}if(dup!==null){hits[dup===-1?1:2]++;continue;}b.push([f,records.length]);groups.set(f.key,b);records.push([272,row,v]);}}
return {n,lo,hi,records,hits};}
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
function parent15(w,z){
const V=Array.from({length:16},(_,i)=>i).filter(i=>i!==z),T=[],E=[],pairs=[],pmap=Array(225).fill(-1),degree=Array(15).fill(0);for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){pmap[15*i+j]=pmap[15*j+i]=pairs.length;pairs.push([i,j]);}
let pos=0;const F=new Uint8Array(32768);for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++){const t=w[pos++]==='1';if([a,b,c].includes(z))continue;const i=a-(a>z),j=b-(b>z),k=c-(c>z),m=1<<i|1<<j|1<<k,faces=[pmap[15*i+j],pmap[15*i+k],pmap[15*j+k]];T.push([i,j,k,m,faces]);if(t){F[m]=1;E.push(faces);degree[i]++;degree[j]++;degree[k]++;}}
const included=new Set();let num=0;for(const[i,j,k,m,faces]of T)if(!F[m]){let covered=false;for(let v=0;v<15;v++)if(!(m>>v&1)&&F[(1<<i)|(1<<j)|(1<<v)]&&F[(1<<i)|(1<<k)|(1<<v)]&&F[(1<<j)|(1<<k)|(1<<v)]){covered=true;break;}if(!covered){num++;for(const e of faces)included.add(e);}}return {V,T,E,pairs,pmap,degree,included:[...included],num,q:E.length,fac:F};
}
function runLowBatch(b,keys,lo,hi){const out=[],receipts=[],ws=new Map(),unc=[];for(const[q,i,z]of keys.slice(lo,hi)){if(!ws.has(i))ws.set(i,unpackWords(b,i,1)[0]);const p=parent15(ws.get(i),z),r=fixedLink(p,10000000,true);if(q!==p.q)throw Error('parent mismatch');receipts.push([q,i,z,r.nodes,r.leaves,r.saturated,r.timeout]);if(r.timeout)unc.push([q,i,z]);for(const G of r.rows)out.push([q,i,z,G]);}return {out,receipts,unc};}
const c=JSON.parse(fs.readFileSync(path.join(__dirname,'inputs.json'))),b=Buffer.concat(c.prior.map(blob)),w=unpackWords(zlib.gunzipSync(blob(c.e335)),0,958),seed=collapse15(w),r=classify272(b,w,seed.data);assert.deepEqual(r.hits,c.hits);assert.deepEqual(r.records,JSON.parse(fs.readFileSync(path.join(__dirname,'parents.json'))));if(process.argv.length===4){const a=Number(process.argv[2]),z=Number(process.argv[3]);const y=runLowBatch(b,r.records,a,z);console.log(JSON.stringify(y));}else console.log(JSON.stringify({all:r.n,marked:r.hits,additional:r.records.length}));
