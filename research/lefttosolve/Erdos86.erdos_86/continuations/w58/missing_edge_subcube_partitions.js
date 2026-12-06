'use strict';
// Exact coordinate-subcube covers, symmetry reduction, and adjacent-layer extensions.
// Run with node missing_edge_subcube_partitions.js.
function census(n,cut=0){
const N=1<<n,ALL=(1n<<BigInt(N))-1n,boxes=[],sites=Array.from({length:N},()=>[]);function pc(x){let k=0;while(x){x&=x-1;k++;}return k;}
for(let axes=0;axes<N;axes++)for(let v=0;v<N;v++)if((v&~axes)===0){let mask=0n;for(let x=0;x<N;x++)if((x&axes)===v)mask|=1n<<BigInt(x);let d=pc(axes),id=boxes.length;boxes.push({axes,v,mask,edges:d*(1<<(n-d)),d});for(let x=0;x<N;x++)if((x&axes)===v)sites[x].push(id);}
const labels=[];const conflict=boxes.map(a=>boxes.map(b=>(a.mask&b.mask)!==0n||pc((a.v^b.v)&a.axes&b.axes)===2)),avail=Array(boxes.length).fill(0),count={};let nodes=0,best=0,total=0,rep=[];
function rec(left,stack,deg,leftN){nodes++;if(!left){labels.push({ids:stack.slice().sort((i,j)=>i-j),deg});total++;count[deg]=(count[deg]||0)+1;if(deg>best){best=deg;rep=[...stack];}return}if(deg+leftN*n<cut)return;let small=null;for(let x=0;x<N;x++)if((left>>BigInt(x))&1n){let poss=sites[x].filter(k=>!avail[k]);if(!poss.length)return;if(small===null||poss.length<small.length)small=poss;}for(let k of small){let b=boxes[k],block=conflict[k];for(let l=0;l<avail.length;l++)if(block[l])avail[l]++;stack.push(k);rec(left^b.mask,stack,deg+b.edges,leftN-(1<<(n-b.d)));stack.pop();for(let l=0;l<avail.length;l++)if(block[l])avail[l]--;}}
rec(ALL,[],0,N);return {labels,boxes,n,nodes,bestEdges:best/2,total,count:Object.fromEntries(Object.entries(count).map(([e,v])=>[e/2,v])),rep:rep.map(k=>[boxes[k].axes,boxes[k].v])};}

function getOrbit(n){
const {boxes,labels}=census(n),N=2**n,full=N-1,ix=new Map(boxes.map((b,i)=>[N*b.axes+b.v,i])), pm=[];function perm(t){if(t.length===n){pm.push(t.slice());return}for(let i=0;i<n;i++)if(!t.includes(i))perm(t.concat(i));}perm([]);
const action=[];for(const p of pm){const lut=Array.from({length:N},(_,x)=>p.reduce((s,j,i)=>s|(((x>>i)&1)<<j),0));for(let z=0;z<N;z++)action.push(boxes.map(b=>ix.get(N*lut[b.axes]+(lut[b.v]^(z&lut[b.axes])))));}
const seen=new Set(),reps=[];for(let l of labels){if(seen.has(l.ids.join(',')))continue;let members=new Set();for(let act of action){let k=l.ids.map(i=>act[i]).sort((a,b)=>a-b).join(',');members.add(k);seen.add(k);}reps.push({ids:l.ids,deg:l.deg,size:members.size});}if(seen.size!==labels.length)throw Error('orbits');return{boxes,labels,reps};}

function layerPairs(r){
const {boxes,labels,reps}=r,N=32;const pc=z=>{let k=0;for(;z;z&=z-1)k++;return k;};const near=boxes.map(a=>boxes.map(b=>+(pc(a.axes&b.axes&(a.v^b.v))===1))),vol=boxes.map(a=>1<<(5-a.d));const signatures=new Map(),peaks=[],hist={};let nodes=0,seen=0,best=-1,model=null,total=0;
for(const P of reps){const idP=new Int16Array(boxes.length);idP.fill(-1);P.ids.forEach((i,k)=>idP[i]=k);const adj=P.ids.map(i=>P.ids.reduce((s,j,k)=>s|(near[i][j]<<k),0));for(const Q of labels){
 let common=0;for(const q of Q.ids)if(idP[q]>=0)common|=1<<idP[q];let forced=0,bad=false;for(const q of Q.ids){if(idP[q]>=0)continue;let n=0;for(let k=0;k<P.ids.length;k++)n|=near[q][P.ids[k]]<<k;if(n&~common){bad=true;break}forced|=n;}if(bad)continue;for(let k=0;k<P.ids.length;k++)if(!((common>>k)&1))forced|=adj[k]&common;const horizontal=(P.deg+Q.deg)/2;
 let mandatory=0;for(let k=0;k<P.ids.length;k++)if((forced>>k)&1)mandatory+=vol[P.ids[k]];let available=common&~forced;seen++;const degreeBefore=Array(7).fill(0);for(const id of [...P.ids,...Q.ids])degreeBefore[1+boxes[id].d]+=vol[id];function split(rem,keep,additional){
 nodes++;if(!rem){const vertical=N-mandatory-additional;const e=horizontal+vertical;const bins=degreeBefore.slice();for(let j=0;j<P.ids.length;j++)if(((common&~keep)>>j)&1){const b=boxes[P.ids[j]],count=2*vol[P.ids[j]];bins[b.d]+=count;bins[b.d+1]-=count;}signatures.set(bins.join(','),bins);hist[e]=(hist[e]||0)+P.size;total+=P.size;if(e>=112){const glue=P.ids.filter((_,k)=>((common&~keep)>>k)&1);peaks.push({P:P.ids.map(k=>[boxes[k].axes,boxes[k].v]),Q:Q.ids.map(k=>[boxes[k].axes,boxes[k].v]),G:glue.map(k=>[boxes[k].axes,boxes[k].v]),e});}if(e>best){best=e;model={P:P.ids,Q:Q.ids,glue:P.ids.filter((_,k)=>((common&~keep)>>k)&1)};}return;}
 const bit=rem&(-rem),k=31-Math.clz32(bit),v=P.ids[k];split(rem^bit,keep,additional+vol[v]);if(!(adj[k]&keep))split(rem^bit,keep|bit,additional);}
 split(available,0,0);
 }}
return {signatures:[...signatures.values()],peaks,n:6,representatives:reps.length,compatibleLayerTests:seen,independentSetNodes:nodes,total,bestEdges:best,hist,model};}

function q7above(seeds,threshold){
const n=6,N=64,pc=v=>{let s=0;for(;v;v&=v-1)s++;return s;};
const boxes=[],byId=new Map;for(let mask=0;mask<N;mask++)for(let x=0;x<N;x++)if(!(x&~mask)){const vol=1<<(n-pc(mask));let mask64=0n;for(let u=0;u<N;u++)if((mask&u)===x)mask64|=1n<<BigInt(u);byId.set(mask*N+x,boxes.length);boxes.push({mask,x,vol,mask64,cost:vol*pc(mask)});}
const gc=Array.from({length:boxes.length},(_,i)=>Uint8Array.from(boxes,b=>pc((b.x^boxes[i].x)&b.mask&boxes[i].mask)));
const results=[];for(const src of seeds){const P=[],G=new Set(src.G.map(([m,x])=>32*m+x));for(const [m,x] of src.G)P.push(byId.get(m*N+x));for(const [m,x] of src.P)if(!G.has(32*m+x))P.push(byId.get((m+32)*N+x));for(const [m,x] of src.Q)if(!G.has(32*m+x))P.push(byId.get((m+32)*N+x+32));const total=1<<P.length;let valid=0,nodes=0,high=null,best=-1,hit=[];
 const forbid=boxes.map((_,i)=>P.reduce((z,j,k)=>z|(Number(gc[i][j]===1)<<k),0));
 for(let sp=0;sp<total;sp++){let left=(1n<<64n)-1n,cross=64,base=0;for(let k=0;k<P.length;k++)if((sp>>k)&1){let t=boxes[P[k]];left^=t.mask64;cross-=t.vol;base+=t.cost;}if(src.e+120+cross<threshold)continue;
  const avail=boxes.map((b,i)=>((b.mask64&left)===b.mask64 && (forbid[i] & ~sp)===0 && P.every((j,k)=>!((sp>>k)&1)||gc[i][j]!==2))?i:-1).filter(i=>i>=0),bySite=Array.from({length:64},(_,x)=>avail.filter(i=>(boxes[i].mask&x)===boxes[i].x));
  function dfs(A,arr,w){nodes++;if(!A){valid++;const edges=src.e+(base+w)/2+cross;if(edges>=threshold)hit.push({edges,sp,arr:arr.slice()});if(edges>best){best=edges;high={sp,arr:arr.slice()}}return;}let poss=null;for(let x=0;x<64;x++)if((A>>BigInt(x))&1n){const v=bySite[x].filter(i=>(boxes[i].mask64 & A)===boxes[i].mask64&&arr.every(j=>gc[i][j]!==2));if(!v.length)return;if(poss===null||v.length<poss.length)poss=v;}for(const i of poss){arr.push(i);dfs(A^boxes[i].mask64,arr,w+boxes[i].cost);arr.pop();}}
  dfs(left,[],0);
 }
 results.push({edges:src.e,tileCount:P.length,valid,nodes,best,high,hit});}return results;}

function oldTiles(src) {
  const glued = new Set(src.G.map(([mask, value]) => 32 * mask + value));
  const lower = src.P.filter(([mask, value]) => !glued.has(32 * mask + value));
  const upper = src.Q.filter(([mask, value]) => !glued.has(32 * mask + value));
  return [...src.G, ...lower.map(([mask,value]) => [mask+32, value]), ...upper.map(([mask,value]) => [mask+32,value+32])];
}
function direct(tiles, n) {
  const side = 2 ** n;
  const at = Array(side).fill(-1);
  for (let x = 0; x < side; x++) {
    tiles.forEach(([mask, value], index) => {
      if ((x & mask) === value) {
        if (at[x] >= 0) throw Error('overlapping boxes');
        at[x] = index;
      }
    });
    if (at[x] < 0) throw Error('uncovered vertex');
  }
  const f = (x,i) => Number(at[x] !== at[x ^ (1 << i)]);
  const degree = {}, faces = Array(5).fill(0);
  let totalDegree = 0;
  for (let x = 0; x < side; x++) {
    let k = 0;
    for(let i=0;i<n;i++) k += f(x,i);
    degree[k] = (degree[k]||0)+1; totalDegree += k;
    for(let i=0;i<n;i++) if(!(x & (1<<i))) for(let j=i+1;j<n;j++) if(!(x & (1<<j))) {
      const a=f(x,i), b=f(x^(1<<j),i), c=f(x,j), d=f(x^(1<<i),j), size=a+b+c+d;
      if(size===1 || size===4 || (size===2 && a!==b && c!==d)) throw Error('forbidden face');
      faces[size]++;
    }
  }
  return {edges:totalDegree/2, degree, faces};
}
const lowerDimensions = [];
for(let n=1;n<=4;n++){const v=census(n);lowerDimensions.push({n,total:v.total,best:v.bestEdges});}
const five=getOrbit(5), six=layerPairs(five);
const seven=q7above(six.peaks,260), sixDegreeSets=[], sevenWitnesses=[];
const allBoxes=[];
for(let mask=0;mask<64;mask++) for(let value=0;value<64;value++) if(!(value & ~mask)) allBoxes.push([mask,value]);
for(let i=0;i<seven.length;i++) {
  const p=oldTiles(six.peaks[i]);
  const v=direct(p,6); if(v.edges!==six.peaks[i].e)throw Error('Q6 edge mismatch');
  if(v.edges===120)sixDegreeSets.push(Object.keys(v.degree));
  for(const h of seven[i].hit) {
    const old=p.filter((_,k)=>(h.sp>>k)&1), lo=p.filter((_,k)=>!((h.sp>>k)&1));
    const tiles=[...old, ...lo.map(([mask,value])=>[mask+64,value]), ...h.arr.map(i=>allBoxes[i]).map(([mask,value])=>[mask+64,value+64])];
    const w=direct(tiles,7);
    if(w.edges!==280 || Object.keys(w.degree).join()!=='4,7') throw Error('Q7 readback');
    sevenWitnesses.push({tiles, ...w});
  }
}
const receipt={lowerDimensions,q5:{partitions:five.labels.length,orbits:five.reps.length,edges:Math.max(...five.labels.map(x=>x.deg/2))},q6:{partitions:six.total,edgeHistogram:six.hist,topDegreeSets:sixDegreeSets,highRepresentatives:six.peaks.length},q7:{levelTest:260,eligibleQ6Degrees:seven.map(x=>x.edges),extensions:seven.map(x=>x.hit.length),actualMaxima:sevenWitnesses},q8Upper:619};

const weights = [0,318,635,596,683,342,570];
let minSlack = Infinity;
for(const hist of six.signatures) {
  const slack = hist.reduce((a,count,d) => a+count*(6*weights[d]-1000*d),0);
  if(slack<0) throw Error('degree price certificate');
  minSlack = Math.min(minSlack,slack);
}
function chooseInteger(n,k) {
  if(k<0 || k>n) return 0n;
  let c=1n;
  for(let i=1;i<=k;i++) c = c*BigInt(n-i+1)/BigInt(i);
  return c;
}
const M=4096;
let maximum=0n, peak=-1;
for(let d=0;d<=M;d++) {
  let value=0n;
  for(let j=0;j<=6;j++) value+=BigInt(weights[j])*chooseInteger(d,j)*chooseInteger(M-d,6-j);
  if(value>maximum){maximum=value;peak=d;}
}
receipt.degreeCertificate={weights, scale:1000, histograms:six.signatures.length, minimumIntegerSlack:minSlack,
  ambientDimension:M, maximizingAmbientDegree:peak, numerator:maximum.toString(),
  denominator:(1000n*chooseInteger(M,6)).toString()};

console.log(JSON.stringify(receipt,null,2));
