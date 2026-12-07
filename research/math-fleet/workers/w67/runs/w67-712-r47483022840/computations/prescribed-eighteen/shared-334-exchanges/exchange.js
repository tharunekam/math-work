function exchangeCount(words,opts={}){const n=16,trip=[],idx=new Map(),V=Array.from({length:n},(_,i)=>i),all=(1<<n)-1;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const t=1<<a|1<<b|1<<c;idx.set(t,trip.length);trip.push(t);}
const blockers=trip.map(m=>V.filter(v=>!(m>>v&1)).map(v=>V.filter(i=>m>>i&1).map(i=>idx.get(m^(1<<i)^(1<<v))))),stat={count:0,words:0,by:{},labelled:0,passed:0,augmentable:0,nonaugmentable:0},out=[];
for(const [id,w]of words){const W=Array.from(w,x=>Number(x));stat.words++;for(let t=0;t<trip.length;t++)if(!W[t]){const B=blockers[t].filter(Q=>Q.every(x=>W[x]));stat.by[B.length]=(stat.by[B.length]||0)+1;if(B.length!==2)continue;stat.count++;for(const x of B[0])for(const y of B[1]){stat.labelled++;
 if(opts.simple){W[t]=1;W[x]=W[y]=0;let aug=false;for(let e=0;e<560&&!aug;e++)if(!W[e]){if(!blockers[e].some(Q=>Q.every(x=>W[x])))aug=true;}W[t]=0;W[x]=W[y]=1;if(aug){stat.augmentable++;continue;}stat.nonaugmentable++;}
 stat.passed++;if(opts.list)out.push([id,t,x,y]);}}}return {stat,out};}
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
module.exports={exchangeCount,reduceOps,prepare16,ordinaryFeature,ordinaryIso};
