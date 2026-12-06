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
      if(x===64){leaves++;signatures.add(h.join(','));if(h[4]===112&&h[7]===16){const v=[];for(let k=0;k<P.length;k++){const b=boxes[P[k]];v.push(state[k]===1?[b.m,b.v]:[b.m+64,b.v]);}for(const id of upper){const b=boxes[id];v.push([b.m+64,b.v+64]);}maxChildren.push(v);}return;}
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

function highEight(Pinput) {
 const w=7,N=1<<w,lookup=new Map(),tile=[],pc=a=>{let n=0;for(;a;a&=a-1)n++;return n;};
 const by=Array.from({length:N},()=>[]);
 for(let m=0;m<N;m++)for(let v=0;v<N;v++)if(!(v&~m)){
   const pts=[];for(let x=0;x<N;x++)if((x&m)===v)pts.push(x);
   let id=tile.length;tile.push({m,v,pts,d:pc(m),vol:pts.length});lookup.set(m*N+v,id);for(let x of pts)by[x].push(id);
 }
 const P=Pinput.map(([m,v])=>lookup.get(m*N+v)), L=tile.length, back=new Int16Array(L).fill(-1);
 P.forEach((id,j)=>{back[id]=j;});
 const conflict=tile.map(a=>{let ids=[];for(let k=0;k<L;k++){const b=tile[k],h=pc(a.m&b.m&(a.v^b.v));if(h===0||h===2)ids.push(k);}return Uint16Array.from(ids);});
 const needs=tile.map(a=>P.map((id,i)=>{const b=tile[id];return pc(a.m&b.m&(a.v^b.v))===1?i:-1}).filter(i=>i>=0));
 const blocked=new Uint16Array(L),used=new Uint8Array(N),state=new Int8Array(P.length);
 const flip=(id,d)=>{for(const j of conflict[id])blocked[j]+=d;for(const x of tile[id].pts)used[x]+=d;};
 let nodes=0,leaves=0;const tally={},facetCounts={},chosen=[],peakTiles=[];
 function search(score,remaining) {
    nodes++; if(280+(score+9*remaining)/2<572)return;
    let x=0;while(x<N&&used[x])x++;
    if(x===N){leaves++;const edges=280+score/2;tally[edges]=(tally[edges]||0)+1;
      const boxes=[];for(let j=0;j<P.length;j++){const b=tile[P[j]];boxes.push(state[j]===1?[b.m,b.v]:[b.m+128,b.v]);}
      for(const id of chosen){const b=tile[id];boxes.push([b.m+128,b.v+128]);}
      if(edges===576)peakTiles.push(boxes);
      const fees=Array(16).fill(0);
      for(const [m,v] of boxes){const d=pc(m),volume=1<<(8-d);
        for(let a=0;a<8;a++){if((m>>a)&1)fees[2*a+((v>>a)&1)]+=(d-1)*volume;
            else {fees[2*a]+=d*volume/2;fees[2*a+1]+=d*volume/2;}}}
      if(fees.reduce((x,y)=>x+y,0)!==14*edges)throw Error("facet incidence");
      const ends=fees.map((z,i)=>z===560?i:-1).filter(i=>i>=0),t=ends.length;
      if(t!==2||(ends[0]>>1)!==(ends[1]>>1))throw Error("expected exactly two parallel maximizing facets");
      const key=[edges,t].join(",");facetCounts[key]=(facetCounts[key]||0)+1;return;}
    for(const id of by[x]){if(blocked[id])continue;
      const b=tile[id],k=back[id];
      if(k>=0){state[k]=1;flip(id,1);search(score+b.d*b.vol,remaining-b.vol);flip(id,-1);state[k]=0;}
      let ok=true;const ns=needs[id];for(const i of ns)if(state[i]<0||(!state[i]&&blocked[P[i]])){ok=false;break;}
      if(!ok)continue;
      chosen.push(id);if(k>=0)state[k]=-1;flip(id,1);const inserted=[];let ds=(b.d+2)*b.vol,dr=b.vol;
      for(const i of ns)if(!state[i]){state[i]=1;const a=tile[P[i]];flip(P[i],1);inserted.push(i);ds+=a.d*a.vol;dr+=a.vol;}
      search(score+ds,remaining-dr);
      for(const i of inserted){state[i]=0;flip(P[i],-1);}
      if(k>=0)state[k]=0;flip(id,-1);chosen.pop();
    }
 }
 search(0,N);return {nodes,leaves,tally,facetCounts,peakTiles};
}
// Geometric vertices count once per constituent tile by its volume.
const six=sixRepresentatives(), reps=six.reps, lengths=six.orbits;
const sum=(a)=>a.reduce((x,y)=>x+y,0);
const pc=(x)=>{let v=0;for(;x;x&=x-1)v++;return v;};
if(reps[0].length!==1||reps[0][0]!==0||lengths[0]!==1)throw Error('first lower facet');
const maxChildren=[];
const hist=new Set(['128,0,0,0,0,0,0,0']);
for(const seed of reps){
 const h=[0,64,0,0,0,0,0,0];
 for(const code of seed){let d=pc(code>>6);h[d+1]+=1<<(6-d);}
 hist.add(h.join(','));
}
// A whole lower facet can span the cube, or be separate from an arbitrary upper partition.
const lowerTotal=sum(lengths);let count=lowerTotal+1;let nodes=0,unweighted=count;
for(let first=1;first<reps.length;first+=10){
 const res=universalSeven(reps,first,Math.min(first+10,reps.length),1e9);
 for(const s of res.signatures)hist.add(s);
 maxChildren.push(...res.maxChildren);
 let prev=0;
 for(const [idx,,leaves] of res.outcomes){
   count+=lengths[idx]*(leaves-prev);unweighted+=leaves-prev;prev=leaves;
 }
 nodes+=res.nodes;
}
const signatures=[...hist].map(s=>s.split(',').map(Number)).sort((a,b)=>{for(let i=0;i<8;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
const weights=[0,2973,5269,5668,6392,3702,5131,5261], slacks=[], edges=new Set();
for(const h of signatures){if(sum(h)!==128)throw Error('vertex totals');const e=sum(h.map((v,d)=>d*v))/2;
 if(!Number.isInteger(e))throw Error('edge parity');edges.add(e);
 const slack=sum(h.map((v,d)=>v*(7*weights[d]-10000*d)));
 if(slack<0)throw Error('degree dual failed');slacks.push(slack);
}
function binom(n,k){if(k<0||n<k)return 0n;let v=1n;for(let t=1;t<=k;t++)v=v*BigInt(n+1-t)/BigInt(t);return v;}
const base=4096, den=10000n*binom(base,7);let best=-1n, at=[];
for(let d=0;d<=base;d++){let v=0n;for(let j=0;j<=7;j++)v+=BigInt(weights[j])*binom(d,j)*binom(base-d,7-j);
 if(v===best)at.push(d);if(v>best){best=v;at=[d];}}
if(maxChildren.length!==1)throw Error("the seven-cube maximum must have a unique normalized extension");
for(const h of signatures)if(h.reduce((v,a,j)=>v+a*j,0)===560&&(h[4]!==112||h[7]!==16))throw Error("uncaptured maximizing histogram");
const sixMax=reps.map((p,i)=>[i,p.reduce((v,code)=>{const d=pc(code>>6);return v+d*2**(6-d);},0)]).filter(([i,s])=>s===240);
if(sixMax.length!==1)throw Error("Q6 peaks have multiple orbits");const maxSevenCount=lengths[sixMax[0][0]];
if(maxSevenCount!==1920)throw Error("Q7 orbit count mismatch");
const normalizedEight=highEight(maxChildren[0]),labeledEight={};
for(const [key,count] of Object.entries(normalizedEight.facetCounts)){
  const [e,t]=key.split(',').map(Number);
  labeledEight[e]=(labeledEight[e]||0)+(16*maxSevenCount/t)*count;
}
for(const count of Object.values(labeledEight))if(!Number.isInteger(count))throw Error("facet orbit weight");
const witness=normalizedEight.peakTiles[0], tileAt=Array(256).fill(-1),faceTypes=[0,0,0,0,0];
for(const [index,[mask,value]] of witness.entries())for(let x=0;x<256;x++)if((x&mask)===value){
 if(tileAt[x]!==-1)throw Error("overlapping witness");tileAt[x]=index;
}
if(tileAt.includes(-1))throw Error("incomplete witness");let readbackEdges=0;
const occupied=(x,i)=>Number(tileAt[x]!==tileAt[x^(1<<i)]);
for(let x=0;x<256;x++)for(let i=0;i<8;i++)if(!(x&(1<<i))){
 readbackEdges+=occupied(x,i);
 for(let j=i+1;j<8;j++)if(!(x&(1<<j))){
  const a=occupied(x,i),b=occupied(x^(1<<j),i),c=occupied(x,j),d=occupied(x^(1<<i),j),t=a+b+c+d;
  if(t===4||t===1||(t===2&&a!==b&&c!==d))throw Error("invalid eight-cube face");faceTypes[t]++;
 }
}
if(readbackEdges!==576)throw Error("eight-cube witness edge count");
console.log(JSON.stringify({q8:{threshold:572,maxSevenCount,readbackEdges,faceTypes,normalizedTally:normalizedEight.tally,
  facetsBySize:normalizedEight.facetCounts,labelledTally:labeledEight,witness:normalizedEight.peakTiles[0]},
  lowerFacets:lowerTotal,lowerFacetOrbits:reps.length,normalizedSixFacetDescriptions:six.states,
 labeledSevenPartitions:count,upperSearchNodesExcludingWholeLower:nodes,unweightedExtensions:unweighted,
 histogramTypes:signatures.length,maximumEdges:Math.max(...edges),largestBelowMaximum:Math.max(...[...edges].filter(v=>v<Math.max(...edges))),
 weights,minimumSlack:Math.min(...slacks),tightTypes:slacks.filter(z=>z===0).length,
 baseDimension:base,largestHypergeometricNumerator:best.toString(),hypergeometricDenominator:den.toString(),maximizingDegrees:at,
 degreeHistograms:signatures},null,2));
