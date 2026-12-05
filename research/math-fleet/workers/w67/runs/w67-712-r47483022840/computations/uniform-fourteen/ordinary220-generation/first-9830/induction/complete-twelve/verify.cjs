'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto'),assert=require('node:assert/strict');
'use strict';

const choose2 = n => n*(n-1)/2;
const choose3 = n => n*(n-1)*(n-2)/6;
const first = mask => 31-Math.clz32(mask&-mask);
const pop = new Uint8Array(1<<14);
for(let mask=1;mask<pop.length;mask++) pop[mask]=1+pop[mask&(mask-1)];
function family(n,word) {
  if(word.length!==choose3(n)||!/^[01]+$/.test(word))throw Error('bad lexical word');
  const full=(1<<n)-1,edges=[],degree=Array(n).fill(0),pairs=[],ix=Array.from({length:n},()=>new Int16Array(n));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){ix[i][j]=ix[j][i]=pairs.length;pairs.push([i,j]);}
  const links=Array.from({length:n},()=>new Uint16Array(n));
  for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1'){
    degree[a]++;degree[b]++;degree[c]++;
    for(const [x,y,z]of[[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])links[x][y]|=1<<z;
    edges.push({a,b,c,mask:(1<<a)|(1<<b)|(1<<c),pairs:[ix[a][b],ix[a][c],ix[b][c]]});
  }
  return {n,word,full,edges,degree,pairs,ix,links,e:edges.length};
}

function audit(T,rows) {
  if(rows.length!==T.n||rows.some((s,i)=>s<0||s>T.full||(s>>i&1)))throw Error('bad arcs');
  for(let i=0;i<T.n;i++)for(let j=i+1;j<T.n;j++) {
    if((rows[i]>>j&1)&&(rows[j]>>i&1))throw Error('opposite arcs');
    let K=T.links[i][j]&~((1<<(j+1))-1);
    for(let s=K;s;s&=s-1){let k=first(s);if(T.links[i][k]&T.links[j][k]&K)throw Error('ordinary tetrahedron');}
  }
  for(const {a,b,c}of T.edges)if(((rows[a]>>b&1)&&(rows[a]>>c&1))||((rows[b]>>a&1)&&(rows[b]>>c&1))||((rows[c]>>a&1)&&(rows[c]>>b&1)))throw Error('ordinary fork');
}


function fastLinks(T,L,emit,limit=Infinity){
 const {n,pairs,ix,degree,links}=T,m=pairs.length,M=m-L,cap=degree.map(d=>d+n-1-L),spare=cap.reduce((a,b)=>a+b,0)-2*M;
 if(spare<0||cap.some(d=>d<0))return {nodes:0,completed:0,aborted:false};
 const low=cap.map(d=>Math.max(0,d-spare)),cls=T.edges.map(t=>t.pairs),by=pairs.map(()=>[]);
 for(const [a,b,c]of cls){by[a].push(b,c);by[b].push(a,c);by[c].push(a,b);}
 const bit=Int8Array.from({length:m},()=>0),left=Int16Array.from({length:n},(_,i)=>T.full^(1<<i)),miss=new Int8Array(n),active=Array.from({length:n},()=>new Int16Array(n)),seq=new Int8Array(m);
 let top=0,omitted=0,nodes=0,completed=0,aborted=false;
 function set(j,s){
  if(bit[j])return bit[j]===s;const [a,b]=pairs[j];seq[top++]=j;bit[j]=s;left[a]^=1<<b;left[b]^=1<<a;
  if(s===1){omitted++;miss[a]++;miss[b]++;}
  else for(let x=links[a][b];x;x&=x-1){const v=first(x);active[v][a]^=1<<b;active[v][b]^=1<<a;}
  return true;
 }
 function rewind(mark){while(top>mark){
  const j=seq[--top],s=bit[j],[a,b]=pairs[j];left[a]^=1<<b;left[b]^=1<<a;bit[j]=0;
  if(s===1){omitted--;miss[a]--;miss[b]--;}else for(let x=links[a][b];x;x&=x-1){const v=first(x);active[v][a]^=1<<b;active[v][b]^=1<<a;}
 }}
 function degreeOK(v){
  const f=left[v],remain=cap[v]-miss[v],minimum=low[v]-miss[v],size=pop[f];if(remain<0||minimum>size)return false;
  if(f&&(!remain||minimum===size)){const s=remain===0?2:1;for(let x=f;x;x&=x-1)if(!set(ix[v][first(x)],s))return false;}
  return true;
 }
 function loop(mark){
  for(;;){
   while(mark<top){
    const j=seq[mark++],[a,b]=pairs[j];if(!degreeOK(a)||!degreeOK(b))return false;
    if(bit[j]===2){const t=by[j];for(let k=0;k<t.length;k+=2){const p=t[k],q=t[k+1];if(bit[p]===2&&!set(q,1)||bit[q]===2&&!set(p,1))return false;}}
   }
   const free=m-top;if(omitted>M||omitted+free<M)return false;
   if(free&&(omitted===M||omitted+free===M)){for(let j=0;j<m;j++)if(!bit[j])set(j,omitted===M?2:1);continue;}
   for(let v=0;v<n;v++){
    const f=left[v],c=cap[v]-miss[v];if(!f||pop[f]<=c+1)continue;
    for(let x=f;x;x&=x-1){const y=first(x);if(pop[active[v][y]&f]>c&&!set(ix[v][y],1))return false;}
   }if(mark===top)return true;
  }
 }
 function hasCover(v,free,k){
  if(pop[free]<=k+1)return true;
  let center=-1,neigh=0,peak=0;
  for(let x=free;x;x&=x-1){const y=first(x),u=active[v][y]&free,d=pop[u];if(d>peak){center=y;neigh=u;peak=d;}}
  if(!peak)return true;if(!k)return false;
  return hasCover(v,free^(1<<center),k-1)||(peak<=k&&hasCover(v,free&~(neigh|(1<<center)),k-peak));
 }
 const scores=new Int16Array(m),used=new Int16Array(m);let stamp=0;
 function dfs(mark){
  if(++nodes>limit){aborted=true;return true;}if(!loop(mark))return false;
  if(top===m){completed++;return emit(bit)??false;}
  for(let v=0;v<n;v++)if(!hasCover(v,left[v],cap[v]-miss[v]))return false;
  scores.fill(0);if(++stamp===30000){stamp=1;used.fill(0);}let pack=0;
  for(let i=0;i<cls.length;i++){const [a,b,c]=cls[i],x=bit[a],y=bit[b],z=bit[c];if(x===1||y===1||z===1)continue;
    const w=x||y||z?6:1;scores[a]+=w;scores[b]+=w;scores[c]+=w;
    if((x||used[a]!==stamp)&&(y||used[b]!==stamp)&&(z||used[c]!==stamp)){if(++pack>M-omitted)return false;if(!x)used[a]=stamp;if(!y)used[b]=stamp;if(!z)used[c]=stamp;}
  }
  let best=-1,peak=-1;for(let j=0;j<m;j++)if(!bit[j]){const [a,b]=pairs[j],s=scores[j]+10/(cap[a]-miss[a])+10/(cap[b]-miss[b]);if(s>peak){peak=s;best=j;}}
  const old=top;for(const x of [2,1]){set(best,x);const stop=dfs(old);rewind(old);if(stop)return true;}return false;
 }
 dfs(0);return {nodes,completed,aborted};
}
function packedLink(T,edgeCount){
 const f=[];const s=fastLinks(T,edgeCount-T.e,vars=>{let mask=0n;for(let j=0;j<vars.length;j++)if(vars[j]===1)mask|=1n<<BigInt(j);f.push(mask.toString(16));});
 return {edgeCount,nodes:s.nodes,omissions:f};
}
function unpackChild(T,mask){
 const mp=BigInt('0x'+mask);let word='',k=0;
 for(let i=0;i<T.n;i++)for(let j=i+1;j<T.n;j++){
  const l=T.n-1-j;word+=T.word.slice(k,k+l)+((mp>>BigInt(T.ix[i][j]))&1n?'0':'1');k+=l;
 }return word;
}
function allLinks(data,n,oldE,start,end,targets){
 const array=data['s'+n+'e'+oldE];return Array.from({length:end-start},(_,offset)=>{const id=start+offset,T=family(n,array[id]);return {oldE,id,cases:targets.map(e=>packedLink(T,e))};});
}
function compactFamily(n,word){
 const D=new Uint8Array(n),link=new Uint16Array(n*n);let i=0,edges=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,i++)if(word[i]==='1'){
  D[a]++;D[b]++;D[c]++;edges++;
  link[a*n+b]|=1<<c;link[b*n+a]|=1<<c;link[a*n+c]|=1<<b;link[c*n+a]|=1<<b;link[b*n+c]|=1<<a;link[c*n+b]|=1<<a;
 }
 if(i!==word.length)throw Error('length');
 const colour=new Uint32Array(n);
 for(let a=0;a<n;a++){
   const pairs=[];for(let b=0;b<n;b++)if(b!==a)pairs.push(D[b]*16+pop[link[a*n+b]]);
   pairs.sort((p,q)=>p-q);let h=Math.imul(D[a]+1,0x01000193);for(const p of pairs)h=Math.imul(h^p,0x01000193);colour[a]=h>>>0;
 }
 const sorted=Array.from(colour).sort((a,b)=>a-b);let key=edges;for(const v of sorted)key=Math.imul(key^v,0x01000193);
 return {n,word,D,link,colour,key:key>>>0};
}
function ordinaryMap(T,U){
 if(T.key!==U.key||T.n!==U.n)return null;
 const n=T.n,img=new Int8Array(n).fill(-1),order=new Int8Array(n);
 function search(used,k){
  if(k===n)return Array.from(img);
  let best=0,u=-1;
  for(let i=0;i<n;i++)if(img[i]<0){
   let opts=0;
   outer:for(let j=0;j<n;j++){
    if((used>>j&1)||T.D[i]!==U.D[j]||T.colour[i]!==U.colour[j])continue;
    for(let a=0;a<k;a++){const x=order[a],y=img[x],src=T.link[i*n+x],dst=U.link[j*n+y];
      if(pop[src]!==pop[dst])continue outer;for(let z=0;z<a;z++){let w=order[z];if((src>>w&1)!==(dst>>img[w]&1))continue outer;}
    }opts|=1<<j;
   }if(!opts)return null;if(u<0||pop[opts]<pop[best]){u=i;best=opts;}
  }
  order[k]=u;for(let a=best;a;a&=a-1){const v=first(a);img[u]=v;const r=search(used|1<<v,k+1);if(r)return r;}img[u]=-1;return null;
 }return search(0,0);
}
function buildIndex(n,words){
 const reps=[],dict=new Map();
 for(let j=0;j<words.length;j++){const T=compactFamily(n,words[j]);if(!dict.has(T.key))dict.set(T.key,[]);
  const bucket=dict.get(T.key);if(bucket.some(i=>ordinaryMap(T,reps[i])))throw Error('duplicate catalogue representative '+j);
  bucket.push(j);reps.push(T);
 }
 return {reps,dict};
}
function findClass(idx,T){
 for(const j of idx.dict.get(T.key)||[]){const pi=ordinaryMap(T,idx.reps[j]);if(pi)return {j,pi:pi.map(x=>x.toString(16)).join('')};}return null;
}
function canonicalFromGrowth(data,n,sets){
 const idx={},w={};
 for(const rows of sets)for(const r of rows){const T=family(n,data['s'+n+'e'+r.oldE][r.id]);for(const c of r.cases){
  const e=c.edgeCount,targets=idx[e]??={reps:[],dict:new Map()},words=w['s'+(n+1)+'e'+e]??=[];
  for(const om of c.omissions){const child=unpackChild(T,om),C=compactFamily(n+1,child);if(!findClass(targets,C)){
    const j=targets.reps.length;targets.reps.push(C);if(!targets.dict.has(C.key))targets.dict.set(C.key,[]);targets.dict.get(C.key).push(j);words.push(child);}
  }
 }}return w;
}
const raw=fs.readFileSync(process.argv[2]||'order11.json.gz');assert.equal(crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex'),'1be94bd44a2c213b441ecca0fce9752245056c2d');
const data=JSON.parse(zlib.gunzipSync(raw)),rows=[allLinks(data,11,101,0,1380,[134,135,136]),allLinks(data,11,101,1380,2732,[134,135,136]),allLinks(data,11,102,0,40,[134,135,136])];
const result=canonicalFromGrowth(data,11,rows),w=JSON.parse(zlib.gunzipSync(fs.readFileSync(process.argv[3]||'generated12.json.gz')));assert.deepEqual(result,w);
const counts={};for(const x of rows.flat())for(const c of x.cases){const t=counts[c.edgeCount]??=[0,0];t[0]+=c.nodes;t[1]+=c.omissions.length;}
console.log(JSON.stringify({counts,classes:Object.fromEntries(Object.entries(result).map(([k,v])=>[k,v.length]))}));
