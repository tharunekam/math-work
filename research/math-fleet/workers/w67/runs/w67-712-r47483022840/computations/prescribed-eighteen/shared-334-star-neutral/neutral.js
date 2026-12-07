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
module.exports={neutralLayer};