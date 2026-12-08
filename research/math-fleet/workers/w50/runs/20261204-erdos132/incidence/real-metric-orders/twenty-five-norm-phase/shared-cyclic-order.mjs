import {pathToFileURL} from 'node:url';
import {readFileSync} from 'node:fs';
// Reconstruct a common cyclic order and a common real order for all physical hues.
const q=5, mod=x=>(x%5+5)%5, V=Array.from({length:25},(_,i)=>i);
const pack=(x,y)=>mod(x)+5*mod(y), sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack((a%5)*(b%5)-2*(a/5|0)*(b/5|0),(a%5)*(b/5|0)+(b%5)*(a/5|0));
const cj=a=>pack(a%5,-(a/5|0)), dot=(a,b)=>mod((a%5)*(b%5)+2*(a/5|0)*(b/5|0));
const H=V.filter(i=>dot(i,i)===1), b=i=>2**i;
const orientationSets=[1,5].map(scale=>H.map(x=>mul(x,scale)).filter(x=>x<sub(0,x)));
const norms=V.map(i=>V.map(j=>dot(sub(i,j),sub(i,j))));
const adj=V.map(i=>V.reduce((a,j)=>a+(norms[i][j]===1?b(j):0),0));
const transforms=H.flatMap(h=>[V.map(x=>mul(h,x)),V.map(x=>mul(h,cj(x)))]);
const pop=v=>{v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};


function build(n){
 const maps=[new Map(),new Map(),new Map(),new Map()];
 const all=(1n<<BigInt(5**(n-1)))-1n;
 for(let index=0;index<5**(n-1);index++){
  const r=[0,...Array.from({length:n-1},(_,i)=>Math.floor(index/5**i)%5)];
  const bit=1n<<BigInt(index);
  for(let d=1;d<n;d++){
   const rows=[];for(let m=1;m<2**n;m++)if(pop(m)===d)rows.push([...r.keys()].filter(i=>m&b(i)));
   for(const a of rows)for(const z of rows)for(const y of rows)for(const w of rows){
    let key=0;
    for(let i=0;i<d;i++){
     const v0=r[a[i]],v1=r[z[d-1-i]],v2=r[y[d-1-i]],v3=r[w[i]];
     if(mod(v0+v3-v1-v2)){key=-1;break;}
     key=key*25+mod(v1-v0)*5+mod(v2-v0);
    }
    if(key>=0)maps[d].set(key,(maps[d].get(key)||0n)|bit);
   }
  }
 }
 return {maps,all};
}
const menu={3:build(3)};
const actualCache=new Map();
function optionsForPair(r,p,q){
 const key=r.join('')+'/'+p+q;
 if(actualCache.has(key))return actualCache.get(key);
 const L=r.length,opts=[];
 for(let a=0;a<L;a++)for(let b=0;b<L;b++)if(mod(r[b]-r[a])===p)
  for(let c=0;c<L;c++)if(mod(r[c]-r[a])===q)
   for(let d=0;d<L;d++)if(mod(r[d]-r[a])===mod(p+q)){
    if((a===b&&c===d)||(a===c&&b===d)||(a===d&&b===c))continue;
    const v=Array(L-1).fill(0);
    for(const [k,s] of [[a,1],[b,-1],[c,-1],[d,1]])if(k)v[k-1]+=s;
    if(v.some(x=>x))opts.push({m:[a,b,c,d],tr:[a,c,b,d],v});
   }
 actualCache.set(key,opts);return opts;
}

// All true squared lengths use one order in the physical real field.
function physicalOrder(T,A,pos,signs,entries){
 const n=T.length, size=12, rows=Array(size).fill(0);
 for(let h=0;h<4;h++){rows[3*h]=6<<(3*h);rows[3*h+1]=4<<(3*h);}
 const sitepos=(i,u)=>pos[i]+(u^((signs>>i)&1))*n;
 const neighbor=(i,u,j,v)=>{
  const rel=(sitepos(j,v)-sitepos(i,u)+2*n)%(2*n);
  return rel<n?[0,rel]:[1,2*n-rel];
 };
 const edges=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  const h=norms[T[i]][T[j]],d=sub(T[j],T[i]),p=mod(-dot(d,A[i])),q=dot(d,A[j]),byMatrix=new Map();
  for(let idx=0;idx<25;idx++)if(entries[h]&(1n<<BigInt(idx))){
   const rr=[0,idx%5,(idx/5)|0];
   for(const opt of optionsForPair(rr,p,q)){
    const key=opt.m.join('');if(!byMatrix.has(key))byMatrix.set(key,{slots:opt.m,mask:0n});
    byMatrix.get(key).mask|=1n<<BigInt(idx);
   }
  }
  if(!byMatrix.size)return false;
  const locations=[];
  for(let u=0;u<2;u++)for(let v=0;v<2;v++){
   const slot=u+2*v, [side,rank]=neighbor(i,u,j,v),[other,back]=neighbor(j,v,i,u);
   locations.push([4*i+2*u+side,rank,slot],[4*j+2*v+other,back,slot]);
  }
  edges.push({h,byMatrix:[...byMatrix.values()],locations});
 }
 edges.sort((a,b)=>a.byMatrix.length-b.byMatrix.length);
 const arcs=Array.from({length:4*n},()=>[]);
 function insert(p,x,y){
  if(x===y||(p[y]&(1<<x)))return false;
  if(p[x]&(1<<y))return true;
  const add=(1<<y)|p[y];
  for(let t=0;t<size;t++)if(t===x||(p[t]&(1<<x)))p[t]|=add;
  return true;
 }
 function search(k,p,pal){
  if(k===edges.length)return true;
  const {h,byMatrix,locations}=edges[k],base=3*(h-1);
  for(const opt of byMatrix){
   const mask=opt.mask&pal[h];if(!mask)continue;
   const next=p.slice();let good=true,added=0;
   for(const [arc,rank,slot] of locations){
    const label=base+opt.slots[slot],other=arcs[arc];
    for(const [r,z] of other){if(!(r<rank?insert(next,z,label):insert(next,label,z))){good=false;break;}}
    if(!good)break;other.push([rank,label]);added++;
   }
   if(good){const v=pal.slice();v[h]=mask;if(search(k+1,next,v))return true;}
   for(let i=0;i<added;i++)arcs[locations[i][0]].pop();
  }
  return false;
 }
 return search(0,rows,entries);
}

function rotations(T,A){
 const n=T.length,B=[0,3,3,3,3];
 const near=T.map((x,i)=>[[],[],[],[],[]]);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
  const v=sub(T[j],T[i]);near[i][norms[T[i]][T[j]]].push({j,p:mod(-dot(v,A[i])),q:dot(v,A[j])});
 }
 const chosen=[0],pos=Array(n).fill(-1);pos[0]=0;
 let orders=0,flagTests=0,hit=0,sample=null;
 function test(){
  orders++;const req=[];
  for(let i=0;i<n;i++)for(let h=1;h<=4;h++){
   const Z=near[i][h].slice().sort((a,b)=>((pos[a.j]-pos[i]+n)%n)-((pos[b.j]-pos[i]+n)%n));
   if(!Z.length)continue;const K=menu[B[h]].maps[Z.length],ans=[];
   for(let g=0;g<1<<Z.length;g++){
    let key=0;for(let l=0;l<Z.length;l++){const {p,q}=Z[l];key=25*key+5*p+((g>>l)&1?mod(-q):q);}
    ans.push(K.get(key)||0n);
   }
   if(ans.every(x=>!x))return;
   let wrap=0;for(let k=0;k<Z.length;k++)if(pos[Z[k].j]<pos[i])wrap|=1<<k;
   req.push({i,h,indices:Z.map(o=>o.j),wrap,ans,all:(1<<Z.length)-1});
  }
  req.sort((a,b)=>b.indices.length-a.indices.length);
  for(let signs=0;signs<1<<n;signs+=2){
   flagTests++;const entries=[0n,...[1,2,3,4].map(h=>menu[B[h]].all)];
   let good=true;
   for(const R of req){
    let g=R.wrap^((signs>>R.i)&1?R.all:0);
    for(let l=0;l<R.indices.length;l++)g^=((signs>>R.indices[l])&1)<<l;
    entries[R.h]&=R.ans[g];if(!entries[R.h]){good=false;break;}
   }
   if(good && physicalOrder(T,A,pos,signs,entries)){hit++;if(!sample)sample={order:[...chosen],signs,palettes:entries.slice(1).map(p=>p.toString(16))};}
  }
 }
 function visit(){
  if(chosen.length===n){if(chosen[1]<chosen[n-1])test();return;}
  for(let x=1;x<n;x++)if(pos[x]<0){pos[x]=chosen.length;chosen.push(x);visit();chosen.pop();pos[x]=-1;}
 }
 visit();return {orders,flagTests,hit,sample};
}
export function cyclicScreen(verifiedRows){
const result=[];
for(const group of verifiedRows){
 const row={thin:group.thin,t:group.t,input:group.examples.length,orders:0,orientationMasks:0,passing:0,configs:0,samples:[]};
 for(const {T,A} of group.examples){
  const q=rotations(T,A);row.orders+=q.orders;row.orientationMasks+=q.flagTests;row.passing+=q.hit;
  if(q.hit){row.configs++;row.samples.push({T,A,...q.sample});}
 }
 result.push(row);
}
return result;
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
 const rows=JSON.parse(readFileSync(new URL('./six-double-screen.json',import.meta.url),'utf8'));
 console.log(JSON.stringify(cyclicScreen(rows),null,2));
}
