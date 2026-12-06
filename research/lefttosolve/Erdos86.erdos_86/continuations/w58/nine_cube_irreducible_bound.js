"use strict";
// Rebuilds the complete seven-dimensional admissible partition census starting from Q5.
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

function sixRepresentatives() {
  const N=32, r=getOrbit(5), b=r.boxes, find=new Map(b.map((q,i)=>[q.axes*N+q.v,i]));
  // Every five-dimensional tile image, indexed by one of the 3,840 isometries.
  const maps=[],perms=[];
  function perm(p){if(p.length===5){perms.push(p);return;}for(let i=0;i<5;i++)if(!p.includes(i))perm(p.concat(i));}perm([]);
  for(const p of perms){
    const lut=Array.from({length:32},(_,x)=>p.reduce((s,j,i)=>s|(((x>>i)&1)<<j),0));
    for(let z=0;z<N;z++)maps.push(b.map(q=>find.get(N*lut[q.axes]+(lut[q.v]^(z&lut[q.axes])))));
  }
  const normalizers=new Map();
  for(const P of r.reps){for(let j=0;j<maps.length;j++){
    const key=P.ids.map(i=>maps[j][i]).sort((a,b)=>a-b).join(',');let out=normalizers.get(key);
    if(!out){out=[];normalizers.set(key,out);}out.push(j);
  }}
  const inverse=maps.map(m=>{let a=new Int16Array(m.length);m.forEach((v,i)=>a[v]=i);return a;});
  const seen=new Set(), reps=[], orbits=[];
  function oldId(a,v){return (a<<6)+v;}
  function sixKey(tiles){return tiles.slice().sort((a,b)=>a-b).join(',');}
  function omit(x,i){return (x&((1<<i)-1))|((x>>(i+1))<<i);}
  function record(P,Q,glues) {
    const G=new Set(glues);
    const tile=[...glues.map(i=>oldId(b[i].axes,b[i].v)),...P.ids.filter(i=>!G.has(i)).map(i=>oldId(32+b[i].axes,b[i].v)),...Q.ids.filter(i=>!G.has(i)).map(i=>oldId(32+b[i].axes,32+b[i].v))];
    const original=sixKey(tile);if(seen.has(original))return;let stabilizer=0;
    reps.push(tile);
    for(let axis=0;axis<6;axis++)for(let bit=0;bit<2;bit++){
      const parts=tile.map(v=>{const m=v>>6,x=v&63;return [find.get((omit(m,axis)<<5)+omit(x,axis)),(m&(1<<axis))?(((x>>axis)&1)^bit):2];});
      const key=parts.filter(v=>v[1]!==1).map(v=>v[0]).sort((a,b)=>a-b).join(',');
      const isos=normalizers.get(key);if(!isos)throw Error('facet outside five-census');
      for(const iso of isos){const inv=inverse[iso];const seq=parts.map(([i,tag])=>{const q=b[inv[i]];return oldId(q.axes+(tag===2?0:32),q.v+(tag===1?32:0));});
         const key=sixKey(seq);seen.add(key);if(key===original)stabilizer++;}
    }
    if(!stabilizer || 46080%stabilizer)throw Error('six stabilizer');orbits.push(46080/stabilizer);
  }
  function layerPairs(r){
const {boxes,labels,reps}=r,N=32;const pc=z=>{let k=0;for(;z;z&=z-1)k++;return k;};const near=boxes.map(a=>boxes.map(b=>+(pc(a.axes&b.axes&(a.v^b.v))===1))),vol=boxes.map(a=>1<<(5-a.d));const hist={},histPairs={},tops=[];let nodes=0,seen=0,best=-1,model=null,total=0;
for(const P of reps){const idP=new Int16Array(boxes.length);idP.fill(-1);P.ids.forEach((i,k)=>idP[i]=k);const adj=P.ids.map(i=>P.ids.reduce((s,j,k)=>s|(near[i][j]<<k),0));for(const Q of labels){
 let common=0;for(const q of Q.ids)if(idP[q]>=0)common|=1<<idP[q];let forced=0,bad=false;for(const q of Q.ids){if(idP[q]>=0)continue;let n=0;for(let k=0;k<P.ids.length;k++)n|=near[q][P.ids[k]]<<k;if(n&~common){bad=true;break}forced|=n;}if(bad)continue;for(let k=0;k<P.ids.length;k++)if(!((common>>k)&1))forced|=adj[k]&common;const horizontal=(P.deg+Q.deg)/2;
 let mandatory=0;for(let k=0;k<P.ids.length;k++)if((forced>>k)&1)mandatory+=vol[P.ids[k]];let available=common&~forced;seen++;function split(rem,keep,additional){
 nodes++;if(!rem){const vertical=N-mandatory-additional;const e=horizontal+vertical;record(P,Q,P.ids.filter((_,k)=>((common&~keep)>>k)&1));hist[e]=(hist[e]||0)+P.size;total+=P.size;if(e>best){best=e;model={P:P.ids,Q:Q.ids,glue:P.ids.filter((_,k)=>((common&~keep)>>k)&1)};}return;}
 const bit=rem&(-rem),k=31-Math.clz32(bit),v=P.ids[k];split(rem^bit,keep,additional+vol[v]);if(!(adj[k]&keep))split(rem^bit,keep|bit,additional);}
 split(available,0,0);
 }}
return {n:6,representatives:reps.length,compatibleLayerTests:seen,independentSetNodes:nodes,total,bestEdges:best,hist,model};}layerPairs(r);
  return {count:reps.length,states:seen.size,reps,orbits};
}

function universalSeven(seeds, from, stop, nodeLimit, wanted) {
  const N=64;
  const pc=v=>{let t=0;for(;v;v&=v-1)t++;return t;};
  const boxes=[],atId=new Int16Array(4096).fill(-1), bySite=Array.from({length:N},()=>[]);
  for(let m=0;m<64;m++)for(let v=0;v<64;v++)if(!(v&~m)){
    const sites=[];for(let x=0;x<64;x++)if((x&m)===v)sites.push(x);
    const i=boxes.length;boxes.push({m,v,d:pc(m),sites,w:sites.length});atId[(m<<6)+v]=i;for(const x of sites)bySite[x].push(i);
  }
  const cover=boxes.map(a=>Uint16Array.from(boxes.map((b,i)=>(pc((a.m&b.m)&(a.v^b.v))===2||((a.v^b.v)&a.m&b.m)===0)?i:-1).filter(u=>u>=0)));
  const signatures=new Set(), outcomes=[], maxChildren=[];let nodes=0, leaves=0;
  for(let idx=from;idx<Math.min(stop,seeds.length);idx++) {
    const seed=seeds[idx],P=seed.map(x=>atId[x]), back=new Int16Array(boxes.length).fill(-1);P.forEach((q,i)=>back[q]=i);
    const force=boxes.map(b=>P.map((id,i)=>pc(boxes[id].m&b.m&(boxes[id].v^b.v))===1?i:-1).filter(i=>i>=0));
    const forbidden=new Uint16Array(boxes.length),point=new Uint8Array(64), state=new Int8Array(P.length), h=new Int16Array(8);
    for(const i of P){const b=boxes[i];h[b.d+1]+=b.w;}
    const upper=[];
    const modify=(id,s)=>{for(const j of cover[id])forbidden[j]+=s;for(const x of boxes[id].sites)point[x]+=s;};
    function rec() {
      if(++nodes>nodeLimit)throw Error('node budget '+idx);
      let x=0;while(x<64&&point[x])x++;
      if(x===64){leaves++;signatures.add(h.join(','));if(h.reduce((s,w,k)=>s+w*k,0)>=448){const v=[];for(let k=0;k<P.length;k++){const b=boxes[P[k]];v.push(state[k]===1?[b.m,b.v]:[b.m+64,b.v]);}for(const id of upper){const b=boxes[id];v.push([b.m+64,b.v+64]);}maxChildren.push(v);}return;}
      for(const id of bySite[x]) {
        if(forbidden[id])continue;
        const k=back[id],b=boxes[id];
        if(k>=0){ // glue this lower tile to its exact upper twin
          state[k]=1;modify(id,1);h[b.d]+=2*b.w;h[b.d+1]-=b.w;rec();h[b.d]-=2*b.w;h[b.d+1]+=b.w;modify(id,-1);state[k]=0;
        }
        const req=force[id];let ok=true;for(const j of req)if(state[j]<0||(!state[j]&&forbidden[P[j]])){ok=false;break;}
        if(!ok)continue;
        upper.push(id);modify(id,1);h[b.d+1]+=b.w;if(k>=0)state[k]=-1;
        const inserted=[];
        for(const j of req)if(!state[j]){const p=P[j],v=boxes[p];state[j]=1;modify(p,1);
          h[v.d]+=2*v.w;h[v.d+1]-=v.w;inserted.push(j);}
        rec();
        for(const j of inserted){const p=P[j],v=boxes[p];h[v.d]-=2*v.w;h[v.d+1]+=v.w;modify(p,-1);state[j]=0;}
        if(k>=0)state[k]=0;h[b.d+1]-=b.w;modify(id,-1);upper.pop();
      }
    }
    rec();outcomes.push([idx,nodes,leaves,signatures.size]);
  }
  return {from,stop,nodes,leaves,signatures:[...signatures],outcomes,maxChildren};
}
function partitionSymmetry(seed,n){
 const N=1<<n,pc=z=>{let d=0;for(;z;z&=z-1)d++;return d;},
 deg=new Uint8Array(N),mask=new Uint16Array(N),axisCounts=Array(n).fill(0),facets=Array.from({length:n},()=>[0,0]);
 for(const[m,v]of seed){let d=pc(m),vol=1<<(n-d);for(let x=0;x<N;x++)if((x&m)===v){deg[x]=d;mask[x]=m;}
 for(let i=0;i<n;i++){if((m>>i)&1){axisCounts[i]+=vol;facets[i][(v>>i)&1]+=(d-1)*vol;}
  else{facets[i][0]+=d*vol/2;facets[i][1]+=d*vol/2;}}}
 let rootBest=null,rootList=[];
 for(let x=0;x<N;x++){
  let tags=Array.from({length:n},(_,i)=>[axisCounts[i],facets[i][(x>>i)&1],facets[i][1-((x>>i)&1)],(mask[x]>>i)&1,deg[x^(1<<i)]].join('/'));
  const key=deg[x]+'|'+tags.slice().sort().join(';');
  if(rootBest===null||key<rootBest){rootBest=key;rootList=[[x,tags]];}else if(key===rootBest)rootList.push([x,tags]);
 }
 let canonical=null, stabilizer=0;
 for(const[x,tags]of rootList){let sort=tags.slice().sort(),used=0,perm=[];
  function rec(){const j=perm.length;if(j===n){
    const to=m=>{let a=0;for(let k=0;k<n;k++)a|=((m>>perm[k])&1)<<k;return a;};
    const vals=seed.map(([m,v])=>to(m)*N+to(v^(x&m))).sort((a,b)=>a-b).join(',');
    if(canonical===null||vals<canonical){canonical=vals;stabilizer=1;}else if(vals===canonical)stabilizer++;return;}
   for(let i=0;i<n;i++)if(!(used&(1<<i))&&tags[i]===sort[j]){
    used|=1<<i;perm.push(i);rec();perm.pop();used^=1<<i;
   }
  }rec();
 }
 return {canonical,stabilizer};
}
function bigExtensions(width,seeds,from,to,threshold,maxUpper,nodeLimit,collect,handler){
 const N=1<<width,L=3**width,pc=v=>{let a=0;for(;v;v&=v-1)a++;return a;};
 const tile=[],key=new Int32Array(N*N).fill(-1),by=Array.from({length:N},()=>0n),I=[],position=new Map(),ptI=[];
 for(let x=0;x<N;x++){ptI[x]=1n<<BigInt(x);position.set(ptI[x],x);}
 const idByBit=new Map();for(let m=0;m<N;m++)for(let v=0;v<N;v++)if(!(v&~m)){
   let q=0n,id=tile.length,w=1<<(width-pc(m));const bit=1n<<BigInt(id);I.push(bit);idByBit.set(bit,id);key[m*N+v]=id;
   for(let x=0;x<N;x++)if((x&m)===v){q|=ptI[x];by[x]|=bit;}tile.push({m,v,q,w,d:pc(m)});
 }
 const conflict=[];for(let i=0;i<L;i++){let a=tile[i],words=new Uint32Array(Math.ceil(L/32));for(let j=0;j<L;j++){let b=tile[j],d=pc(a.m&b.m&(a.v^b.v));if(d===0||d===2)words[j>>5]|=1<<(j&31);}
 let hex='';for(let j=words.length-1;j>=0;j--)hex+=words[j].toString(16).padStart(8,'0');conflict.push(BigInt('0x'+hex));}
 const all=(1n<<BigInt(L))-1n,allPoints=(1n<<BigInt(N))-1n,result=[];
 for(let z=from;z<to;z++){
 const seed=seeds[z],P=seed.map(([m,v])=>key[m*N+v]),base=P.reduce((s,i)=>s+tile[i].w*tile[i].d,0)/2;
 const Pbit=P.map((_,j)=>1n<<BigInt(j)),Pidx=new Map(P.map((v,i)=>[v,i])),needs=[],canNot=[],combined=[],rmPoints=[],req=[],pbitMap=new Map(Pbit.map((b,i)=>[b,i]));
 for(let i=0;i<L;i++){const a=tile[i],ids=[];let forbid=0n,force=0n,conf=conflict[i],pts=a.q;
  for(let j=0;j<P.length;j++){let b=tile[P[j]],d=pc(a.m&b.m&(a.v^b.v));if(d===1){ids.push(j);force|=Pbit[j];conf|=conflict[P[j]];pts|=b.q;}else if(d===0||d===2)forbid|=Pbit[j];}
  needs.push(force);canNot.push(forbid);combined.push(conf);rmPoints.push(pts);req.push(ids);}
 let nodes=0,leaves=0,best=0,tally={},winners=[],path=[];
 function rec(available,left,blocked,spanned,rawScore,rem,spvol){
  nodes++;if(nodes>nodeLimit)throw Error('limit '+z+' '+nodes);
  if(base+(rawScore+(width+2)*rem)/2<threshold||base+(width===8?Math.min(base,maxUpper):maxUpper)+N-spvol<threshold)return;
  if(left===0n){let edges=base+rawScore/2;tally[edges]=(tally[edges]||0)+1;leaves++;best=Math.max(best,edges);
   if(collect||handler){const cells=P.map((id,j)=>{const b=tile[id];return [b.m+((spanned&Pbit[j])?0:N),b.v];});
    for(const id of path){const b=tile[id];cells.push([b.m+N,b.v+N]);}
    if(handler)handler(cells,z,edges);if(collect)winners.push(cells);}
   return;}
  const x=position.get(left&-left);let choices=available&by[x];
  while(choices){const bit=choices&-choices;choices^=bit;const id=idByBit.get(bit),b=tile[id],k=Pidx.get(id);
   if(k!==undefined)rec(available&~conflict[id],left&~b.q,blocked,spanned|Pbit[k],rawScore+b.w*b.d,rem-b.w,spvol+b.w);
   if(needs[id]&blocked)continue;
   let add=0,delta=0;for(let newBits=needs[id]&~spanned;newBits;){const a=newBits&-newBits;newBits^=a;const q=tile[P[pbitMap.get(a)]];add+=q.w;delta+=q.d*q.w;}
   path.push(id);rec(available&~combined[id],left&~rmPoints[id],blocked|canNot[id],spanned|needs[id],rawScore+(b.d+2)*b.w+delta,rem-b.w-add,spvol+add);path.pop();
  }
 }
 rec(all,allPoints,0n,0n,0,N,0);result.push({z,base,nodes,leaves,best,tally,winners});
 }
 return result;
}
function allLargeEight(seeds,threshold){
 const canon=(p,n)=>partitionSymmetry(p,n).canonical,big=bigExtensions,N=128,pc=x=>{let c=0;for(;x;x&=x-1)c++;return c;},global=new Set(),list=[],classes=[],counts=[],fixed=[],states=[];
 function stab(p){const key=new Set(p.map(([m,v])=>N*m+v)),w=Array(7).fill(0),facets=Array.from({length:7},()=>[0,0]);
  for(const [m,v]of p){let d=pc(m),vol=1<<(7-d);for(let i=0;i<7;i++){if((m>>i)&1){w[i]+=vol;facets[i][(v>>i)&1]+=(d-1)*vol;}else {facets[i][0]+=d*vol/2;facets[i][1]+=d*vol/2;}}}
  const maps=[],perm=[],sig=w.map((x,i)=>[x,Math.min(...facets[i]),Math.max(...facets[i])].join(','));
  function rec(used){const j=perm.length;if(j===7){const lut=Array.from({length:128},(_,m)=>perm.reduce((v,p,i)=>v+(((m>>i)&1)<<p),0));
    for(let z=0;z<128;z++){if(!p.every(([m,v])=>key.has(128*lut[m]+(lut[v]^(lut[m]&z)))))continue;maps.push([lut,z]);}return;}
   for(let i=0;i<7;i++)if(!(used&(1<<i))&&sig[i]===sig[j]){perm.push(i);rec(used|(1<<i));perm.pop();}}
  rec(0);return maps;
 }
 const identity=p=>p.map(([m,v])=>m*256+v).sort((a,b)=>a-b).join(',');
 const maps=seeds.map(stab);let current=-1,seen=new Set();
 function visit(p,z,e){if(current!==z){seen=new Set();current=z;}
  counts[z]=(counts[z]||0)+1;const id=identity(p);if(seen.has(id))return;
  fixed[z]=(fixed[z]||0)+1;for(const [lut,s] of maps[z]){
   const name=identity(p.map(([m,v])=>[(m&128)+lut[m&127],(v&128)+(lut[v&127]^(s&lut[m&127]))]));seen.add(name);
  }
  const canonical=canon(p,8);if(!global.has(canonical)){global.add(canonical);list.push(p);classes.push(e);}
 }
 const result=big(7,seeds,0,seeds.length,threshold,280,1e8,false,visit);
 return {reps:list,classes,counts,fixed,states:result.map(v=>[v.nodes,v.leaves])};
}
function geometry(p,n){const N=2**n,L=Array(N).fill(-1),h=Array(n+1).fill(0),C=Array(n).fill(0),F=Array.from({length:n},()=>[0,0]),types=[0,0,0,0,0],d=new Uint8Array(N),k=z=>z?1+k(z&(z-1)):0;for(const [j,[m,v]]of p.entries()){h[k(m)]+=1<<(n-k(m));for(let x=0;x<N;x++)if((x&m)===v){if(L[x]!==-1)throw Error("overlap");L[x]=j;d[x]=k(m)}}if(L.includes(-1))throw Error("cover");for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){const a=+(L[x]!==L[x^(1<<i)]);C[i]+=a;for(let j=0;j<n;j++)if(j!==i)F[j][(x>>j)&1]+=a;for(let j=i+1;j<n;j++)if(!(x&(1<<j))){let u=x^(1<<i),v=x^(1<<j),w=u^(1<<j),b=+(L[v]!==L[w]),c=+(L[x]!==L[v]),d=+(L[u]!==L[w]),z=a+b+c+d;if(z===1||z===4||z===2&&a!=b&&c!=d)throw Error("forbidden");types[z]++}}return {tileCount:p.length,degreeHistogram:h,axisEdges:C,facets:F,faceCounts:types,edges:C.reduce((s,v)=>s+v,0)}}


function boundedDegreeCheck(q8){const moderate=[],binom=(n,k)=>{let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return v;};let slope=0,num=0,den=1;for(let j=0;j<q8.reps.length;j++){const g=geometry(q8.reps[j],8),h=g.degreeHistogram,hi=h[7]+h[8],lo=h[0]+h[1]+h[2],u=256*(g.edges-512)+lo;if(!hi){if(g.edges!==512||lo)throw Error("bounded-degree branch");moderate.push(h);}else if(u*den>num*hi){num=u;den=hi;}}return {eightHighProfilesWithMaximumAtMostSix:moderate,rootDegreeTwoTwelveNumerator:binom(6,2),rootDegreeTwoTwelveDenominator:binom(12,8),highDegreePriceNumerator:num,highDegreePriceDenominator:den};}
function verifyLogarithmicFamily(){
 const tiles=[[7,2],[7,5],[11,0],[13,1],[14,6],[11,11],[13,12],[14,8]];
 const color=[0,0,1,2,3,1,2,3],base=geometry(tiles,4);
 for(let i=0;i<tiles.length;i++)for(let j=0;j<i;j++)if(color[i]===color[j]){
   const [a,b]=tiles[i],[u,v]=tiles[j];let t=a&u&(b^v),k=0;for(;t;t&=t-1)k++;
   if(k<3)throw Error("same-color tiles too close");
 }
 const product=[];for(let i=0;i<tiles.length;i++)for(const [m,v] of tiles){
  const z=4+4*color[i], [a,b]=tiles[i];product.push([a+(m<<z),b+(v<<z)]);
 }
 const count=x=>{let r=0;for(;x;x&=x-1)r++;return r;};
 let separationChecks=0,total=0;
 for(let i=0;i<product.length;i++){
   const [m,v]=product[i];if(count(m)!==6||(v&~m))throw Error("regularity");
   total+=2**(20-count(m));for(let j=0;j<i;j++){
     const [u,w]=product[j],d=count(m&u&(v^w));if(d===0||d===2)throw Error("separation");separationChecks++;
   }
 }
 if(total!==2**20)throw Error("incomplete composition");
 return {baseTiles:tiles,colors:color,dimension:4,baseDegrees:base.degreeHistogram,
  doubleDimension:20,doubleDegree:6,doubleTileCount:product.length,separationChecks};
}

const q6=sixRepresentatives(), q7=universalSeven(q6.reps,1,q6.reps.length,1e8);
const seen7=new Map();
for(const tiles of q7.maxChildren){
  const key=partitionSymmetry(tiles,7).canonical;
  if(!seen7.has(key))seen7.set(key,tiles);
}
const q8=allLargeEight([...seen7.values()],512);
function irreducible(p,n){
 const key=new Set(p.map(([m,v])=>(m<<n)|v));
 for(const [m,v]of p)for(let bits=m;bits;bits&=bits-1){let e=bits&-bits;if(key.has((m<<n)|(v^e))&&p.length>2)return false;}
 for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){let [m,v]=p[i],u=p[j];m&=u[0]&~(u[1]^v);v&=m;if(!m)continue;
   let before;do{before=m;for(const[a,b]of p)if(!((b^v)&a&m)){m&=a;v&=m;if(!m)break;}}while(m&&m!==before);if(m)return false;
 }return true;}
function lowerUnions(p){const sets=new Set();for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){
 let m=p[i][0]&p[j][0]&~(p[i][1]^p[j][1]),v=p[i][1]&m,old;
 do{old=m;for(const [a,b] of p)if(!((b^v)&a&m)){m&=a;v&=m;}}while(m!==old);
 let s=0n;for(let k=0;k<p.length;k++)if(!((p[k][1]^v)&p[k][0]&m))s|=1n<<BigInt(k);sets.add(s);
 }const list=[...sets];return list.filter(b=>!list.some(a=>a!==b&&(a&b)===a));}
function eightIrreducibleExtensions(width,seeds,from,to,threshold,maxUpper,nodeLimit,collect,handler){
 const N=1<<width,L=3**width,pc=v=>{let a=0;for(;v;v&=v-1)a++;return a;};
 const tile=[],key=new Int32Array(N*N).fill(-1),by=Array.from({length:N},()=>0n),I=[],position=new Map(),ptI=[];
 for(let x=0;x<N;x++){ptI[x]=1n<<BigInt(x);position.set(ptI[x],x);}
 const idByBit=new Map();for(let m=0;m<N;m++)for(let v=0;v<N;v++)if(!(v&~m)){
   let q=0n,id=tile.length,w=1<<(width-pc(m));const bit=1n<<BigInt(id);I.push(bit);idByBit.set(bit,id);key[m*N+v]=id;
   for(let x=0;x<N;x++)if((x&m)===v){q|=ptI[x];by[x]|=bit;}tile.push({m,v,q,w,d:pc(m)});
 }
 const conflict=[];for(let i=0;i<L;i++){let a=tile[i],words=new Uint32Array(Math.ceil(L/32));for(let j=0;j<L;j++){let b=tile[j],d=pc(a.m&b.m&(a.v^b.v));if(d===0||d===2)words[j>>5]|=1<<(j&31);}
 let hex='';for(let j=words.length-1;j>=0;j--)hex+=words[j].toString(16).padStart(8,'0');conflict.push(BigInt('0x'+hex));}
 const all=(1n<<BigInt(L))-1n,allPoints=(1n<<BigInt(N))-1n,result=[];
 for(let z=from;z<to;z++){
 const seed=seeds[z],P=seed.map(([m,v])=>key[m*N+v]),base=P.reduce((s,i)=>s+tile[i].w*tile[i].d,0)/2;
 const mix=lowerUnions(seed);
 const Pbit=P.map((_,j)=>1n<<BigInt(j)),Pidx=new Map(P.map((v,i)=>[v,i])),needs=[],canNot=[],combined=[],rmPoints=[],req=[],pbitMap=new Map(Pbit.map((b,i)=>[b,i]));
 for(let i=0;i<L;i++){const a=tile[i],ids=[];let forbid=0n,force=0n,conf=conflict[i],pts=a.q;
  for(let j=0;j<P.length;j++){let b=tile[P[j]],d=pc(a.m&b.m&(a.v^b.v));if(d===1){ids.push(j);force|=Pbit[j];conf|=conflict[P[j]];pts|=b.q;}else if(d===0||d===2)forbid|=Pbit[j];}
  needs.push(force);canNot.push(forbid);combined.push(conf);rmPoints.push(pts);req.push(ids);}
 const must=P.map(()=>0n);for(let i=0;i<L;i++)for(let j of req[i])must[j]|=I[i];const reversed=canNot.map((bits,i)=>{let ss=0n;for(let t=bits;t;){let b=t&-t;t^=b;ss|=must[pbitMap.get(b)];}return ss;});
 const pAt=new Int32Array(N);for(let j of P){let b=tile[j];for(let x=0;x<N;x++)if((x&b.m)===b.v)pAt[x]=j;}
 let nodes=0,leaves=0,best=0,tally={},winners=[],path=[];
 function rec(available,left,blocked,spanned,rawScore,rem,spvol,nonBan){
 for(const u of mix)if((spanned&u)===u||(blocked&u)===u)return;
 const horizontal=rawScore/2-(N-rem-spvol);
 if(horizontal+rem/2>base||width*(base+rawScore/2+rem/2)>2*(width+1)*base)return;
  nodes++;if(nodes>nodeLimit)throw Error('limit '+z+' '+nodes);
  if(base+(rawScore+(width+2)*rem)/2<threshold||base+maxUpper+N-spvol<threshold)return;
  if(left===0n){let edges=base+rawScore/2;tally[edges]=(tally[edges]||0)+1;leaves++;best=Math.max(best,edges);
   if(collect||handler){const cells=P.map((id,j)=>{const b=tile[id];return [b.m+((spanned&Pbit[j])?0:N),b.v];});
    for(const id of path){const b=tile[id];cells.push([b.m+N,b.v+N]);}
    if(handler)handler(cells,z,edges);if(collect)winners.push(cells);}
   return;}
  const x=position.get(left&-left);let choices=available&by[x];const local=pAt[x];choices&=(~nonBan|I[local]);
  while(choices){const bit=choices&-choices;choices^=bit;const id=idByBit.get(bit),b=tile[id],k=Pidx.get(id);
   if(k!==undefined)rec(available&~conflict[id],left&~b.q,blocked,spanned|Pbit[k],rawScore+b.w*b.d,rem-b.w,spvol+b.w,nonBan);
   if(k!==undefined||(nonBan&bit)||(needs[id]&blocked))continue;
   let add=0,delta=0;for(let newBits=needs[id]&~spanned;newBits;){const a=newBits&-newBits;newBits^=a;const q=tile[P[pbitMap.get(a)]];add+=q.w;delta+=q.d*q.w;}
   path.push(id);rec(available&~combined[id],left&~rmPoints[id],blocked|canNot[id],spanned|needs[id],rawScore+(b.d+2)*b.w+delta,rem-b.w-add,spvol+add,nonBan|reversed[id]);path.pop();
  }
 }
 rec(all,allPoints,0n,0n,0,N,0,0n);result.push({z,base,nodes,leaves,best,tally,winners});
 }
 return result;
}
const seeds=q8.reps.map((p,i)=>({p,e:q8.classes[i]})).sort((a,b)=>b.e-a.e).map(v=>v.p);
const result={threshold:1150,lowerFacetThreshold:512,seedClasses:seeds.length,nodes:0,candidates:0,irreducibles:0};
const totals=eightIrreducibleExtensions(8,seeds,0,seeds.length,1150,576,60000000,false,(p,z,e)=>{
 result.candidates++;if(irreducible(p,9))result.irreducibles++;
});
for(const x of totals)result.nodes+=x.nodes;
if(result.irreducibles!==0||result.seedClasses!==358)throw Error('nine-axis bound');
console.log(JSON.stringify(result,null,2));