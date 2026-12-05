'use strict';
const fs=require('node:fs'),z=require('node:zlib'),assert=require('node:assert/strict');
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
const d=JSON.parse(z.gunzipSync(fs.readFileSync('generated12.json.gz'))),expected=JSON.parse(fs.readFileSync('no175.json'));
const got=[...allLinks(d,12,135,0,89,[175]),...allLinks(d,12,136,0,4,[175])];assert.deepEqual(got,expected);
assert.equal(got.reduce((a,r)=>a+r.cases[0].omissions.length,0),0);
const masks=fs.readFileSync('ordinary174.txt','utf8').trim().split(/\s+/),a=JSON.parse(fs.readFileSync('no221.json'));assert.equal(masks.length,138);
for(let i=0;i<masks.length;i++){const r=packedLink(family(13,masks[i]),221);assert.equal(r.omissions.length,0);assert.deepEqual(a[i],{id:i,nodes:r.nodes});}
console.log(JSON.stringify({no175_parents:got.length,no175_nodes:got.reduce((a,r)=>a+r.cases[0].nodes,0),no221_parents:masks.length,no221_nodes:a.reduce((s,r)=>s+r.nodes,0)}));
