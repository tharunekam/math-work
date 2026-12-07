const fs=require('node:fs'),zlib=require('node:zlib'),assert=require('node:assert/strict');
const words=zlib.gunzipSync(fs.readFileSync(__dirname+'/parents.gz')).toString().trim().split(/\r?\n/);
const lines=zlib.gunzipSync(fs.readFileSync(__dirname+'/directions.tsv.gz')).toString().trim().split(/\r?\n/).map(s=>s.split('\t').map(Number));
const receipts=require('./receipt.json');assert.equal(words.length,105);assert.equal(lines.length,225);
function sizes(n){const a=new Uint8Array(1<<n);for(let j=1;j<a.length;j++)a[j]=1+a[j&(j-1)];return a;}
function extendMarked(n,R,T,h0,settings,emit){const N=1<<n,F=N-1,pc=sizes(n),iso=R.map(m=>pc[m]),C=x=>x*(x-1)/2,stats={incoming:0,pairs:0,empty:0,unforced:0,oneholes:0};
 const incCost=new Uint16Array(N);for(let m=1;m<N;m++){const b=m&-m;incCost[m]=incCost[m^b]+iso[31-Math.clz32(b)];}const valid=[];
 for(let ix=0;ix<n;ix++)for(let j=ix+1;j<n;j++)valid.push((1<<ix)|(1<<j));
 const parentA=iso.reduce((a,b)=>a+b,0);for(let I=0;I<N;I++){
 const p=pc[I],legal=new Map;for(let k=0;k<=n-p;k++)for(const hn of settings.holes){const e=T.length+C(n)-incCost[I]-C(k)-hn,a=parentA+p+k;if(settings.allow(e,a,k,p,hn,I))legal.set(k+32*hn,e);}if(!legal.size)continue;stats.incoming++;
 const rowsI=R.map((r,j)=>r|((I>>j&1)<<n)),needed=T.filter(t=>{for(let z=t&I;z;z&=z-1){const j=31-Math.clz32(z&-z);if(R[j]&t)return false;}return true;});const rem=F^I;for(let O=rem;;O=(O-1)&rem){const k=pc[O],zero=legal.has(k),one=legal.has(k+32);if(zero||one){stats.pairs++;
 let is=F,uncovered=false;for(const t of needed){const x=t&O;if(x&(x-1))continue;uncovered=true;is&=t;if(!one||pc[is]<2)break;}
 if(!uncovered||one&&pc[is]>=2){let allowed=[];if(!uncovered&&zero)allowed.push(0);if(one){for(const pair of valid){if(uncovered&&(pair&is)!==pair)continue;const i=31-Math.clz32(pair&-pair),j=31-Math.clz32(pair^(pair&-pair));if((O&pair)===pair||((I>>i&1)&&(R[i]>>j&1))||((I>>j&1)&&(R[j]>>i&1)))continue;allowed.push(pair);}}
  if(allowed.length)stats.empty++;for(const hole of allowed){if(hole)stats.oneholes++;else stats.unforced++;const oldOrd=T.slice(),r=[...rowsI,O];for(const pair of valid){if(pair===hole||(O&pair)===pair)continue;const b=pair&-pair,i=31-Math.clz32(b),j=31-Math.clz32(pair^b);if(((I>>i&1)&&(R[i]>>j&1))||((I>>j&1)&&(R[j]>>i&1)))continue;oldOrd.push((1<<n)|pair);}if(oldOrd.length!==legal.get(k+(hole?32:0)))throw Error('link reconstruction');emit(r,oldOrd,h0+!!hole,{I,O,hole});}
 }}if(!O)break;}
 }return stats;}
function twinGroups(R,T){const n=R.length,edges=new Set(T),groups=[];function same(i,j){const x=(1<<i)|(1<<j),sw=m=>{const p=m&x;return !p||p===x?m:m^x;};for(let v=0;v<n;v++)if(R[v===i?j:v===j?i:v]!==sw(R[v]))return false;return T.every(m=>edges.has(sw(m)));}for(let i=0;i<n;i++){const g=groups.find(c=>same(i,c[0]));if(g)g.push(i);else groups.push([i]);}return groups;}
function parsed(n,w){let i=0,a=[];for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let z=y+1;z<n;z++)if(w[i++]==='1')a.push(1<<x|1<<y|1<<z);if(i!==w.length)throw Error('length');return a;}function first273(R,T,emit){
 let z={0:0,1:0,canonical:[0,0],checked:0},seen=new Set,gs=twinGroups(R,T);
 const stats=extendMarked(15,R,T,27,{holes:[0,1],allow:(e,a,d,inc,hn)=>e>=328&&e<=334&&d>=3&&d<=8&&a>=84&&a<=100},(r,t,h,{I,O,hole})=>{
  z[h-27]++;const sig=gs.map(g=>g.map(i=>(I>>i&1)+2*(O>>i&1)+4*(hole>>i&1)).sort().join('')).join('/');if(seen.has(sig))return;seen.add(sig);z.canonical[h-27]++;emit(r,t,h,{I,O,hole});
 });return {counts:z,stats};}
function firstBitset(R,T,h=27){
 const n=15,N=32768,F=N-1,C=v=>v*(v-1)/2,pc=sizes(n),out=R.map(x=>pc[x]),A=out.reduce((a,b)=>a+b,0);
 const blocks=Math.ceil(T.length/32),elem=Array.from({length:n},()=>new Uint32Array(blocks)),covered=Array.from({length:n},()=>new Uint32Array(blocks)),pair=Array.from({length:n*n},()=>new Uint32Array(blocks));
 const membership=new Uint8Array(N);for(const [j,t] of T.entries()){
  membership[t]=1;let b=j>>5,m=1<<(j&31);
  for(let i=0;i<n;i++)if(t>>i&1){elem[i][b]|=m;if(R[i]&t)covered[i][b]|=m;for(let a=0;a<i;a++)if(t>>a&1)pair[a*n+i][b]|=m;}}
 const Igood=new Uint32Array(N*blocks),anyO=new Uint32Array(N*blocks),manyO=new Uint32Array(N*blocks),cost=new Int16Array(N);
 for(let v=1;v<N;v++){const b=v&-v,e=31-Math.clz32(b),p=v^b,off=v*blocks,old=p*blocks;cost[v]=cost[p]+out[e];
  for(let j=0;j<blocks;j++){Igood[off+j]=Igood[old+j]|covered[e][j];anyO[off+j]=anyO[old+j]|elem[e][j];manyO[off+j]=manyO[old+j]|(anyO[old+j]&elem[e][j]);}}
 const limit=new Uint32Array(blocks).fill(4294967295);if(T.length%32)limit[blocks-1]=(2**(T.length%32))-1;
 const marks=[];let visits=0;
 for(let I=0;I<N;I++){const oni=pc[I],off=I*blocks,ok0=new Uint8Array(16),ok1=new Uint8Array(16);let has=false;
  for(let k=3;k<=8;k++){let e=T.length+105-cost[I]-C(k),a=A+oni+k;
    if(a<84||a>100)continue;ok0[k]=Number(e>=328&&e<=334);ok1[k]=Number(e-1>=328&&e-1<=334);has||=!!(ok0[k]||ok1[k]);}
  if(!has)continue;const rem=F^I,validPair=(i,j,O)=>!((O>>i&1)&&(O>>j&1))&&!((I>>i&1)&&(R[i]>>j&1))&&!((I>>j&1)&&(R[j]>>i&1));
  for(let O=rem;;O=(O-1)&rem){let k=pc[O];if(ok0[k]||ok1[k]){visits++;const at=O*blocks;let j=0,m=0;
   for(;j<blocks;j++){m=limit[j]&~(Igood[off+j]|manyO[at+j]);if(m)break;}
   if(!m){if(ok0[k])marks.push([I,O,0]);if(ok1[k])for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(validPair(a,b,O))marks.push([I,O,(1<<a)|(1<<b)]);}
   else if(ok1[k]){const first=T[j*32+31-Math.clz32(m&-m)];
     for(let x=first;x;x&=x-1){const e=x&-x,q=first^e,lo=q&-q,a=31-Math.clz32(lo),b=31-Math.clz32(q^lo);if(!validPair(a,b,O))continue;
      let coveredAll=true;const inPair=pair[n*a+b];for(let t=j;t<blocks;t++)if(limit[t]&~(Igood[off+t]|manyO[at+t]|inPair[t])){coveredAll=false;break;}if(coveredAll)marks.push([I,O,q]);}}
  }if(!O)break;}
 }
 return {visits,marks};
}
let pairs=0;for(let i=0;i<lines.length;i++){const [j,...rows]=lines[i],T=parsed(15,words[j]),a=first273(rows,T,()=>{throw Error('unexpected first lift');}),b=firstBitset(rows,T);assert.equal(a.stats.pairs,receipts.direct[i]);assert.equal(b.visits,a.stats.pairs);assert.equal(b.marks.length,0);pairs+=b.visits;}
console.log(JSON.stringify({parents:lines.length,pairs,valid:0}));