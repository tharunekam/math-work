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

function invariant(T){
 const ds=T.degree,L=T.links;
 const vk=ds.map((d,i)=>d+':'+ds.flatMap((v,j)=>i===j?[]:[v*16+pop[L[i][j]]]).sort((a,b)=>a-b).join(','));
 return vk.sort().join(';');
}
function iso(T,U){
 if(T.n!==U.n||T.e!==U.e)return false;const n=T.n,a=Array(n).fill(-1),used=[];
 function rec(mask){
  if(mask===T.full)return true;
  let best=0,i0=-1;
  for(let i=0;i<n;i++)if(a[i]<0){
   let c=0;
   outer:for(let j=0;j<n;j++){
    if((mask>>j&1)||T.degree[i]!==U.degree[j])continue;
    for(let p=0;p<used.length;p++){
     const x=used[p];
     if(pop[T.links[i][x]]!==pop[U.links[j][a[x]]])continue outer;
     for(let q=0;q<p;q++){const y=used[q];if((T.links[i][x]>>y&1)!==(U.links[j][a[x]]>>a[y]&1))continue outer;}
    }c|=1<<j;
   }
   if(!c)return false;
   if(i0<0||pop[c]<pop[best]){i0=i;best=c;}
  }
  used.push(i0);
  for(let s=best;s;s&=s-1){const j=first(s);a[i0]=j;if(rec(mask|1<<j))return true;}
  a[i0]=-1;used.pop();return false;
 }return rec(0);
}
function root5(){
  const w=[];
  for(let m=0;m<1<<10;m++)if(pop[m]>=7){const str=Array.from({length:10},(_,i)=>String(m>>i&1)).join(''),T=family(5,str);
    try{audit(T,Array(5).fill(0));}catch{continue;}if(T.e>7)throw Error('unexpected ordinary five extremum');if(!w.some(B=>iso(T,B)))w.push(T);}
  return w;
}
function pop32(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function ordinaryChildren(T,e,handle){
 const L=e-T.e,n=T.n,m=T.pairs.length,omit=m-L;
 const slack=T.degree.map(x=>x+n-1-L),A=[],B=[];
 for(const edge of T.edges){let a=0,b=0;for(const i of edge.pairs)if(i<30)a|=1<<i;else b|=1<<(i-30);A.push(a);B.push(b);}
 if(omit<0||omit>m||slack.some(c=>c<0))return {nodes:0,children:0};
 const incA=Array(n).fill(0),incB=Array(n).fill(0);
 T.pairs.forEach(([i,j],k)=>{if(k<30){incA[i]|=1<<k;incA[j]|=1<<k;}else{incB[i]|=1<<(k-30);incB[j]|=1<<(k-30);}});
 let nodes=0,children=0;
 function visit(a,b,f,g,remaining){
  nodes++;
  if(!remaining){
    for(let i=0;i<A.length;i++)if(!(A[i]&a)&&!(B[i]&b))return;
    let w='',p=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const l=n-j-1,h=T.ix[i][j],missing=h<30?(a>>h&1):(b>>(h-30)&1);
      w+=T.word.slice(p,p+l)+(missing?'0':'1');p+=l;
    }children++;handle(w);return;
  }
  for(let i=0;i<n;i++)if(!slack[i]){f&=~incA[i];g&=~incB[i];}
  if(pop32(f)+pop32(g)<remaining)return;
  let s=0,t=0,len=99,pack=0,seenA=0,seenB=0;
  for(let i=0;i<A.length;i++)if(!(a&A[i])&&!(b&B[i])){
    const x=f&A[i],y=g&B[i];if(!(x|y))return;
    const l=pop32(x)+pop32(y);if(l<len){len=l;s=x;t=y;}
    if(!(x&seenA)&&!(y&seenB)){if(++pack>remaining)return;seenA|=x;seenB|=y;}
  }
  if(!(s|t)){s=f;t=g;}
  for(;s;s&=s-1){const bit=s&-s,k=first(bit),[u,v]=T.pairs[k];slack[u]--;slack[v]--;f&=~bit;visit(a|bit,b,f,g,remaining-1);slack[u]++;slack[v]++;}
  for(;t;t&=t-1){const bit=t&-t,k=30+first(bit),[u,v]=T.pairs[k];slack[u]--;slack[v]--;g&=~bit;visit(a,b|bit,f,g,remaining-1);slack[u]++;slack[v]++;}
 }visit(0,0,(1<<Math.min(30,m))-1,(1<<Math.max(0,m-30))-1,omit);return {nodes,children};
}function ordinaryLevel(data,n,start=0,end=Infinity){
 const high={5:7,6:14,7:24,8:36,9:54,10:77,11:103},low={5:7,6:13,7:22,8:35,9:52,10:74,11:101};
 function list(j){
   if(j===5)return root5();
   const v=[];for(let e=low[j];e<=high[j];e++)for(const w of data['s'+j+'e'+e]||[])v.push(family(j,w));return v;
 }
 const old=list(n-1),roster=list(n),index=new Map();
 for(let i=0;i<roster.length;i++){const T=roster[i],key=invariant(T);if(!index.has(key))index.set(key,[]);if(index.get(key).some(j=>iso(T,roster[j])))throw Error('duplicate roster class '+n+'/'+i);index.get(key).push(i);}
 let calls=0,children=0;const used=new Set();
 for(let i=start;i<Math.min(end,old.length);i++)for(let e=low[n];e<=high[n];e++){
   const v=ordinaryChildren(old[i],e,w=>{
     const T=family(n,w),match=(index.get(invariant(T))||[]).find(j=>iso(T,roster[j]));
     if(match===undefined)throw Error('missing representative: '+w);
     used.add(match);
   });calls+=v.nodes;children+=v.children;
 }
 return {n,start,end:Math.min(end,old.length),parents:old.length,roster:roster.length,calls,children,seen:[...used].sort((a,b)=>a-b)};
}
const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto');
function read(file,expected){
 const s=fs.readFileSync(file),oid=crypto.createHash('sha1').update('blob '+s.length+'\0').update(s).digest('hex');if(oid!==expected)throw Error('wrong input '+file);
 return JSON.parse(zlib.gunzipSync(s));
}
const data={...read('order6-10.json.gz','0f023882d31b9148bb1073935d41a60d058d8b51'),...read('order11.json.gz','1be94bd44a2c213b441ecca0fce9752245056c2d')};
for(let n=6;n<=11;n++){const r=ordinaryLevel(data,n);if(r.roster!==r.seen.length)throw Error('unused class');console.log(JSON.stringify(r));}
