'use strict';
function edgeMap(n){const E=[],id=Array.from({length:n},()=>Array(n).fill(-1));for(let j=1;j<n;j++)for(let i=0;i<j;i++){id[i][j]=id[j][i]=E.length;E.push([i,j]);}return {E,id};}
const {E:E6,id:I6}=edgeMap(6),P6=[];
function permute(v,left){if(!left.length){P6.push({v:v.slice(),e:E6.map(([i,j])=>I6[v[i]][v[j]])});return;}
 for(let k=0;k<left.length;k++){v.push(left[k]);permute(v,[...left.slice(0,k),...left.slice(k+1)]);v.pop();}}
permute([],[0,1,2,3,4,5]);
function matrix(word,n){const A=Array.from({length:n},()=>Array(n).fill(-1));let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)A[i][j]=A[j][i]=word[k++];return A;}
const codes=(a,base)=>a.reduce((x,y)=>x*base+y,0);
function digits(n,k,base){const v=Array(k);while(k){v[--k]=n%base;n=Math.floor(n/base);}return v;}
function normalized(raw){const map=Array(8).fill(-1),back=[];return {W:raw.map(x=>{if(map[x]<0){map[x]=back.length;back.push(x);}return map[x];}),back};}
function canonical(W){let best=null,indices=[];const local=new Int8Array(8),work=new Int8Array(15);
 for(let h=0;h<P6.length;h++){local.fill(-1);const p=P6[h].e;let count=0,cmp=best?0:-1,j=0;
  for(;j<15;j++){const c=W[p[j]];let x=local[c];if(x<0)x=local[c]=count++;work[j]=x;if(!cmp&&x!==best[j])cmp=x-best[j];if(cmp>0)break;}
  if(cmp>0)continue;if(cmp<0){best=work.slice();indices=[h];}else indices.push(h);
 }return {key:codes([...best],7),indices};
}
function frame(raw,z){const p=P6[z],arr=p.e.map(e=>raw[e]),{back}=normalized(arr),map=Array(8).fill(-1);back.forEach((c,i)=>map[c]=i);return {p:p.v,map,back};}
function index(patterns){
 const reps=new Map(),book=new Map();let deletions=0;
 for(const w of patterns){const A=matrix(w,7);for(let omit=0;omit<7;omit++){deletions++;const six=Array.from({length:7},(_,i)=>i).filter(i=>i!==omit),raw=E6.map(([i,j])=>A[six[i]][six[j]]),nw=normalized(raw).W,k=codes(nw,7);
   let shape=reps.get(k);if(!shape){shape=canonical(nw);reps.set(k,shape);}let options=book.get(shape.key);if(!options){options=new Set();book.set(shape.key,options);}
   for(const p of shape.indices){const F=frame(raw,p),ext=F.p.map(i=>A[six[i]][omit]),m=F.map.slice();let q=F.back.length;
    const seq=ext.map(c=>{if(m[c]<0)m[c]=q++;return m[c];});options.add(codes(seq,7));}
 }}
 return {keys:book.size,deletions,entries:[...book].map(([k,v])=>[k,[...v].sort((a,b)=>a-b)]).sort((a,b)=>a[0]-b[0])};
}
function resolver(data){
 const book=new Map(data.entries),cache=new Map();function extensions(raw,globalCount=6){
  const nw=normalized(raw).W,k=codes(nw,7);let shape=cache.get(k);if(!shape){shape=canonical(nw);cache.set(k,shape);}
  const words=book.get(shape.key);if(!words)return [];
  const {p,back}=frame(raw,shape.indices[0]),left=Array.from({length:globalCount},(_,j)=>j).filter(x=>!back.includes(x)),out=[];
  for(const w of words){const v=digits(w,6,7),q=1+Math.max(...v);
   function rec(values,available){if(values.length>=q){const X=Array(6);for(let j=0;j<6;j++)X[p[j]]=values[v[j]];out.push(X);return;}
    for(const x of available)rec([...values,x],available.filter(v=>v!==x));}
   rec(back,left);
  }return out;
 }function accepts(raw,ext){const nw=normalized(raw).W,k=codes(nw,7);let shape=cache.get(k);if(!shape){shape=canonical(nw);cache.set(k,shape);}const options=book.get(shape.key);if(!options)return false;const {p,map,back}=frame(raw,shape.indices[0]);let q=back.length;const v=p.map(i=>{const c=ext[i];if(map[c]<0)map[c]=q++;return map[c];});return options.includes(codes(v,7));}
 return {extensions,accepts};
}

function compile(A,order,data){
 const book=resolver(data),constraints=[];
 if(A.length!==7)throw Error('seven marked sites required');
 for(let omit=0;omit<7;omit++){
  const scope=order.map((v,k)=>[v,k]).filter(([v])=>v!==omit),pins=scope.map(([v])=>v),positions=scope.map(([,k])=>k);
  const raw=E6.map(([i,j])=>A[pins[i]][pins[j]]),oldMask=raw.reduce((mask,c)=>mask|1<<c,0);
  const possible=Array.from({length:7},(_,i)=>new Uint8Array(7**i)),full=possible[6];
  if(oldMask===127)full.fill(1);else{
   for(let code=0;code<117649;code++){let n=code,mask=oldMask;for(let i=0;i<6;i++){mask|=1<<(n%7);n=Math.floor(n/7);}if(mask===127)full[code]=1;}
   for(const v of book.extensions(raw,7))full[codes(v,7)]=1;
  }
  for(let depth=6;depth>0;depth--)for(let code=0;code<possible[depth].length;code++)if(possible[depth][code])possible[depth-1][Math.floor(code/7)]=1;
  constraints.push({positions,possible});
 }
 return spokes=>{
  for(const {positions,possible} of constraints){let depth=0,code=0;for(const k of positions){if(k>=spokes.length)break;depth++;code=7*code+spokes[k];}if(!possible[depth][code])return false;}
  return true;
 };
}

module.exports={E6,edgeMap,matrix,canonical,index,resolver,compile};
if(require.main===module){const fs=require('node:fs'),P=JSON.parse(fs.readFileSync(process.argv[2],'utf8')).patterns;console.log(JSON.stringify(index(P)));}
