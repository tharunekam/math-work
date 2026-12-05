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
function matchGrowth(parentData,order,groups,indexes,opt={}){
 const summary={},records=[],unmatched=[];
 for(const row of groups){
  const word=parentData['s'+order+'e'+row.oldE][row.id],T=family(order,word);
  const m={oldE:row.oldE,id:row.id,cases:[]};
  for(const result of row.cases){
   const targets=indexes[result.edgeCount],maps=[],stats=summary[result.edgeCount]??={nodes:0,children:0,unmatched:0};
   stats.nodes+=result.nodes;
   for(const om of result.omissions){
    stats.children++;let W=unpackChild(T,om),C=compactFamily(order+1,W);
    const hit=findClass(targets,C);if(!hit){stats.unmatched++;if(unmatched.length<(opt.limit??25))unmatched.push({oldE:row.oldE,id:row.id,target:result.edgeCount,om,word:W});}
    else maps.push([om,hit.j,hit.pi]);
   }m.cases.push({edge:result.edgeCount,nodes:result.nodes,maps});
  }records.push(m);
 }
 return {summary,records,unmatched};
}
function isPairwiseValid(T){
 const zeros=Array(T.n).fill(0);audit(T,zeros);return true;
}
function explicitMap(parent,om,target,pi){
 const word=unpackChild(parent,om),n=parent.n+1,from=compactFamily(n,word),to=compactFamily(n,target);
 const p=Array.from(pi,d=>parseInt(d,16));
 if(p.length!==n||new Set(p).size!==n||p.some(i=>i<0||i>=n||!Number.isInteger(i)))return false;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)
  if((from.link[i*n+j]>>k&1)!==(to.link[p[i]*n+p[j]]>>p[k]&1))return false;
 return true;
}function scanOrdinalParent(word,catalogue,verify=true){
 const T=family(13,word);if(T.e!==173&&T.e!==174)throw Error('bad E13');
 const grow=packedLink(T,220),outputs=[],missing=[];
 for(const m of grow.omissions){
  const w=unpackChild(T,m),child=compactFamily(14,w),hit=findClass(catalogue,child);if(!hit){missing.push([m,w]);continue;}
  if(verify&&!explicitMap(T,m,catalogue.reps[hit.j].word,hit.pi))throw Error('witness is not a permutation');
  outputs.push([m,hit.j,hit.pi]);
 }return {nodes:grow.nodes,completions:grow.omissions.length,outputs,missing};
}
function rowSets(T){
 const {n,full,links}=T;
 return links.map((r,i)=>{
  const ind=new Uint8Array(full+1);ind[0]=1;const sets=[];
  for(let m=0;m<=full;m++){
   if(m){const t=m&(m-1);ind[m]=!(m>>i&1)&&!(r[first(m)]&t)&&ind[t];}
   if(ind[m])sets.push(m);
  }
  return sets.sort((a,b)=>pop[b]-pop[a]||a-b);
 });
}

function rowBoundProof(T,target){
 const options=rowSets(T),n=T.n,allow=Array.from({length:n},(_,i)=>T.full^(1<<i)),memo=options.map(()=>new Map());
 function best(i,d){let s=memo[i].get(d);if(s===undefined){s=options[i].find(m=>(m&~d)===0);memo[i].set(d,s);}return s;}
 const rows=allow.map((d,i)=>best(i,d));let calls=0,leaves=0;
 function rec(sum){
   calls++;if(sum<target){leaves++;return null;}
   let choice=null,score=-1;
   for(let i=0;i<n;i++)for(let x=rows[i]&~((1<<(i+1))-1);x;x&=x-1){
    const j=first(x);if(!(rows[j]>>i&1))continue;
    const r=best(i,allow[i]&~(1<<j)),s=best(j,allow[j]&~(1<<i));
    const a=pop[rows[i]]-pop[r],b=pop[rows[j]]-pop[s],gain=100*Math.min(a,b)+a+b;
    if(gain>score){score=gain;choice=[i,j,r,s,a,b];}
   }
   if(!choice){audit(T,rows);return rows.slice();}
   const [i,j,r,s,a,b]=choice,ri=rows[i],rj=rows[j];allow[i]^=1<<j;rows[i]=r;
   let z=rec(sum-a);rows[i]=ri;allow[i]^=1<<j;if(z)return z;
   allow[j]^=1<<i;rows[j]=s;z=rec(sum-b);rows[j]=rj;allow[j]^=1<<i;return z;
 }
 const witness=rec(rows.reduce((q,r)=>q+pop[r],0));return {calls,leaves,witness};
}
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const root=__dirname;
function hash(b){return crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');}
function pinned(name,oid){const b=fs.readFileSync(path.join(root,name));assert.equal(hash(b),oid);return b;}
function maskMember(tar){
 for(let at=0;at+512<=tar.length;){
  const h=tar.subarray(at,at+512),str=(a,b)=>h.subarray(a,b).toString('ascii').split('\0')[0],name=str(0,100),n=parseInt(str(124,136).trim()||'0',8);if(!name)break;
  if(name.split('/').at(-1)==='verified13.masks.gz')return zlib.gunzipSync(tar.subarray(at+512,at+512+n));
  at+=512+512*Math.ceil(n/512);
 }throw Error('missing packed masks');
}
function inputs(){
 const packed=maskMember(pinned('ordinary173-source.tar','242efcc19fbba5e854758aaa7a0c65c9893f4fb3')),rows=[];
 assert.equal(packed.length,13577*36);
 for(let i=0;i<13577;i++){let w='',s=0;for(let p=0;p<286;p++){const b=packed[i*36+(p>>3)]>>(p&7)&1;w+=b;s+=b;}assert.equal(s,173);rows.push(w);}
 const high=pinned('ordinary174.txt','f5e08c85697be5f82cf867a77c0e66c370926f6a').toString('ascii').trim().split(/\s+/);
 const targets=pinned('ordinary220.txt','57cf51797ba3bd9ac1fa52c32d5a7ede36f44766').toString('ascii').trim().split(/\s+/);
 assert.equal(high.length,138);assert.equal(targets.length,286);return {173:rows,174:high,targets};
}

function main(){
 const [mode,e0,lo0,hi0]=process.argv.slice(2),data=inputs(),cat=buildIndex(14,data.targets);
 if(mode==='check'){
  const e=Number(e0),lo=Number(lo0),hi=Number(hi0);assert([173,174].includes(e)&&Number.isInteger(lo)&&Number.isInteger(hi)&&lo>=0&&hi>lo&&hi<=data[e].length);
  for(let id=lo;id<hi;id++){const z=scanOrdinalParent(data[e][id],cat);console.log(JSON.stringify({id,oldE:e,...z}));if(z.missing.length)process.exitCode=3;}
 }else if(mode==='orient'){
  for(let i=0;i<data.targets.length;i++){const T=family(14,data.targets[i]),checks=[];let found=false;
    for(let t=66;t>=0;t--){const r=rowBoundProof(T,t);checks.push({t,calls:r.calls,leaves:r.leaves});if(r.witness){assert(t<66);console.log(JSON.stringify({i,max:t,witness:r.witness,checks}));found=true;break;}}
    assert(found);
  }
 }else if(mode==='verify'){
  const mf=JSON.parse(fs.readFileSync(path.join(root,'manifest.json'))),seen=new Set(),reached=new Set(),sum={};
  for(const [name,oid]of Object.entries(mf.files)){
   assert(/^[0-9_-]+\.json\.gz$/.test(name));const b=pinned('parents/'+name,oid),rows=JSON.parse(zlib.gunzipSync(b));
   for(const r of rows){const {id,oldE,nodes,completions,outputs,missing}=r,k=oldE+'/'+id;assert(!seen.has(k)&&[173,174].includes(oldE)&&Number.isInteger(id)&&id>=0&&id<data[oldE].length);seen.add(k);
    assert(!missing.length&&outputs.length===completions&&Number.isSafeInteger(nodes)&&nodes>=0);const T=family(13,data[oldE][id]),distinct=new Set();
    for(const [mask,target,pi]of outputs){assert(Number.isInteger(target)&&target>=0&&target<data.targets.length&&!distinct.has(mask));assert(explicitMap(T,mask,data.targets[target],pi));distinct.add(mask);reached.add(target);}
    const x=sum[oldE]??={parents:0,nodes:0,completions:0};x.parents++;x.nodes+=nodes;x.completions+=completions;
    if(process.argv.includes('--rerun'))assert.deepEqual({nodes,completions,outputs,missing},scanOrdinalParent(data[oldE][id],cat));
   }
  }
  assert.equal(seen.size,13715);assert.equal(reached.size,286);assert.deepEqual(sum,mf.counts);
  const arcs=JSON.parse(pinned('arc-optima.json',mf.arc_optima_oid));assert.equal(arcs.length,286);
  for(let i=0;i<arcs.length;i++){
   const T=family(14,data.targets[i]),a=arcs[i];assert.equal(a.i,i);assert(a.max<=65);audit(T,a.witness);assert.equal(a.witness.reduce((t,r)=>t+pop[r],0),a.max);
   assert.equal(rowBoundProof(T,a.max+1).witness,null);
  }
  console.log(JSON.stringify({complete:true,counts:sum,ordinary_types:reached.size}));
 }else throw Error('use check E START END, orient, or verify [--rerun]');
}
if(require.main===module)main();
