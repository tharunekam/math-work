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
  if(base+(rawScore+(width+2)*rem)/2<threshold||base+maxUpper+N-spvol<threshold)return;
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
function allSevenClasses(seeds,threshold,from,to){
 const canon=(p,n)=>partitionSymmetry(p,n).canonical,big=bigExtensions,N=64,pc=x=>{let c=0;for(;x;x&=x-1)c++;return c;},global=new Set(),list=[],classes=[],counts=[],fixed=[],states=[];
 function stab(p){const key=new Set(p.map(([m,v])=>N*m+v)),w=Array(6).fill(0),facets=Array.from({length:6},()=>[0,0]);
  for(const [m,v]of p){let d=pc(m),vol=1<<(6-d);for(let i=0;i<6;i++){if((m>>i)&1){w[i]+=vol;facets[i][(v>>i)&1]+=(d-1)*vol;}else {facets[i][0]+=d*vol/2;facets[i][1]+=d*vol/2;}}}
  const maps=[],perm=[],sig=w.map((x,i)=>[x,Math.min(...facets[i]),Math.max(...facets[i])].join(','));
  function rec(used){const j=perm.length;if(j===6){const lut=Array.from({length:64},(_,m)=>perm.reduce((v,p,i)=>v+(((m>>i)&1)<<p),0));
    for(let z=0;z<64;z++){if(!p.every(([m,v])=>key.has(64*lut[m]+(lut[v]^(lut[m]&z)))))continue;maps.push([lut,z]);}return;}
   for(let i=0;i<6;i++)if(!(used&(1<<i))&&sig[i]===sig[j]){perm.push(i);rec(used|(1<<i));perm.pop();}}
  rec(0);return maps;
 }
 const identity=p=>p.map(([m,v])=>m*128+v).sort((a,b)=>a-b).join(',');
 const bases=seeds.map(p=>p.reduce((s,[m,v])=>s+pc(m)*(1<<(6-pc(m))),0)/2),maps=seeds.map((p,i)=>i>=from&&i<to?stab(p):null);let current=-1,seen=new Set();
 function visit(p,z,e){const base=bases[z];if(6*e>14*base)return;const facets=new Int16Array(14);
 for(const[m,v]of p){let d=pc(m),vol=1<<(7-d);for(let i=0;i<7;i++){if((m>>i)&1){facets[2*i+((v>>i)&1)]+=(d-1)*vol;}else {facets[2*i]+=d*vol/2;facets[2*i+1]+=d*vol/2;}}}
 if(facets.some(f=>f>2*base))return;
 if(current!==z){seen=new Set();current=z;}
  counts[z]=(counts[z]||0)+1;const id=identity(p);if(seen.has(id))return;
  fixed[z]=(fixed[z]||0)+1;for(const [lut,s] of maps[z]){
   const name=identity(p.map(([m,v])=>[(m&64)+lut[m&63],(v&64)+(lut[v&63]^(s&lut[m&63]))]));seen.add(name);
  }
  const canonical=canon(p,7);if(!global.has(canonical)){global.add(canonical);list.push(p);classes.push(e);}
 }
 const result=big(6,seeds,from,to,threshold,120,1e8,false,visit);
 return {reps:list,classes,counts,fixed,states:result.map(v=>[v.nodes,v.leaves])};
}
function irreducible(p,n){
 const key=new Set(p.map(([m,v])=>(m<<n)|v));
 for(const [m,v]of p)for(let bits=m;bits;bits&=bits-1){let e=bits&-bits;if(key.has((m<<n)|(v^e))&&p.length>2)return false;}
 for(let i=0;i<p.length;i++)for(let j=0;j<i;j++){let [m,v]=p[i],u=p[j];m&=u[0]&~(u[1]^v);v&=m;if(!m)continue;
   let before;do{before=m;for(const[a,b]of p)if(!((b^v)&a&m)){m&=a;v&=m;if(!m)break;}}while(m&&m!==before);if(m)return false;
 }return true;}
function componentChecks(P,n){
 const N=1<<n,pc=z=>{let d=0;for(;z;z&=z-1)d++;return d},A=P.reduce((a,[m])=>a|m,0),T=new Int16Array(N).fill(-1);
 for(let i=0;i<P.length;i++)for(let x=0;x<N;x++)if((x&P[i][0])===P[i][1]){if(T[x]>=0)throw Error('overlap');T[x]=i;}
 const seen=new Uint8Array(N);let components=0,modules=0,joins=0;
 for(let x=0;x<N;x++)if(!seen[x]){let queue=[x];seen[x]=1;for(let i=0;i<queue.length;i++){const z=queue[i];if(T[z]<0||((x^z)&~A))throw Error('component escaping');for(let j=0;j<n;j++){let y=z^(1<<j);if(T[z]!==T[y]&&!seen[y]){seen[y]=1;queue.push(y);}}}if(queue.length!==1<<pc(A))throw Error('not a full retained component');components++;}
 for(let b=1;b<N;b++)for(let z=b;;z=(z-1)&b){
   const kids=[];let ok=true;for(let i=0;i<P.length;i++){const [m,v]=P[i];if((v^z)&m&b)continue;if((m&b)!==b){ok=false;break;}kids.push(i);}
   if(ok&&kids.length>1&&kids.length<P.length){modules++;for(let i=0;i<P.length;i++)if(!kids.includes(i)){const [m,v]=P[i],d=pc(b&m&(v^z));if(d===2)throw Error('coarsening');for(let j of kids){const [a,u]=P[j];if((d===1)!==(pc(a&m&(u^v))===1))throw Error('nonmodule');joins++;}}}
   if(!z)break;
 }
 function path(p){
   let box=null,inside=[];for(let i=0;i<p.length&&!box;i++)for(let j=0;j<i&&!box;j++){const [a,u]=p[i],[b,v]=p[j];let m=a&b&~(u^v),z=u&m,old;
    do{old=m;for(const[c,w]of p)if(!((w^z)&c&m)){m&=c;z&=m;}}while(m&&m!==old);
    if(m){box=[m,z];inside=p.map(([a,v],k)=>(a&m)===m&&(v&m)===z?k:-1).filter(k=>k>=0);}
   }
   if(!box)return p.map(([m])=>pc(m)+1);
   const exterior=p.filter((_,i)=>!inside.includes(i)),out=path([...exterior,box]),incoming=out.pop(),inn=path(inside.map(i=>[p[i][0]&~box[0],p[i][1]&~box[0]]));
   const res=[];let a=0,b=0;for(let i=0;i<p.length;i++)res.push(inside.includes(i)?incoming*inn[a++]:out[b++]);return res;
 }
 const moments=path(P),weighted=moments.reduce((s,q,i)=>s+(1<<(n-pc(P[i][0])))*q,0);
 if(weighted>N*(1+pc(A)))throw Error('clique moment');
 return {components,modules,joins,weighted};
}

function factorPrice(p,dimension=7){
 const d=p.map(([m])=>m.toString(2).replace(/0/g,'').length),v=d.map(k=>(1<<dimension)>>k);
 const n=p.length,bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),id=new Map(bits.map((x,i)=>[x,i])),neighbors=Array(n).fill(0n),cliques=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){let k=p[i][0]&p[j][0]&(p[i][1]^p[j][1]);if(k&&!(k&(k-1))){neighbors[i]|=bits[j];neighbors[j]|=bits[i];}}
 function search(chosen,P,X){
  if(!P&&!X){cliques.push(chosen);return;}
  const u=P|X,pivot=id.get(u&-u);let candidates=P&~neighbors[pivot];
  while(candidates){const bit=candidates&-candidates,j=id.get(bit);candidates^=bit;
   search([...chosen,j],P&neighbors[j],X&neighbors[j]);P^=bit;X|=bit;}
 }
 search([],(1n<<BigInt(n))-1n,0n);
 const totalDegree=v.reduce((s,w,i)=>s+w*d[i],0);
 for(const exponent of [0,4]){
   const w=cliques.map(c=>1n<<BigInt(exponent*c.length)),L=w.reduce((s,x)=>s+x,0n);
   const A=p.map((_,i)=>cliques.reduce((s,c,j)=>s+(c.includes(i)?w[j]:0n),0n));
   let product=1n<<BigInt(totalDegree);for(let i=0;i<n;i++)product*=A[i]**BigInt(3*v[i]);
   const cost=L**BigInt(3*(1<<dimension));if(product>=cost){if(product!==cost && product**245n < cost**245n*(1n<<BigInt(3*totalDegree)))throw Error('strict entropy margin');return {exponent,cliques:cliques.length,equality:product===cost};}
 }throw Error('factor price fails');
}
const prices={uniform:0,weighted:0,equalities:[],cliques:0};
const six=sixRepresentatives().reps.map(p=>p.map(z=>[z>>6,z&63]));
const code=new Map(),add=p=>{const s=partitionSymmetry(p,7);if(!code.has(s.canonical))code.set(s.canonical,{p,aut:s.stabilizer});};
add([[0,0]]);
for(const [a,b] of [[1,100],[100,195],[195,six.length]]){
 const part=allSevenClasses(six,0,a,b);for(const p of part.reps)add(p);
}
let labelled=0,irreducibles=0,tightPrime=[],q7Controls={cases:0,components:0,modules:0,joins:0};
for(const {p,aut}of code.values()){
 labelled+=(128*5040)/aut;const u=p.reduce((s,[m])=>s|m,0);
 if(irreducible(p,7)){irreducibles++;const price=factorPrice(p);prices[price.exponent?'weighted':'uniform']++;prices.cliques+=price.cliques;if(price.equality)prices.equalities.push(p.length);if(u===127){
   let h=Array(8).fill(0);for(let [m]of p){let d=m.toString(2).replace(/0/g,'').length;h[d]+=128>>d;}
   tightPrime.push({tileCount:p.length,edges:h.reduce((s,v,k)=>s+v*k,0)/2,degreeHistogram:h});
 }}
 const c=componentChecks(p,7);q7Controls.cases++;for(let k of ['components','modules','joins'])q7Controls[k]+=c[k];
}
if(labelled!==638971462)throw Error('independent full labelled Q7 checksum');
const small={cases:0,components:0,modules:0,joins:0};
for(let n=1;n<=5;n++){const {boxes,labels}=census(n);for(const q of labels){const p=q.ids.map(k=>[boxes[k].axes,boxes[k].v]),r=componentChecks(p,n);small.cases++;for(let k of ['components','modules','joins'])small[k]+=r[k];}}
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
 const Pbit=P.map((_,j)=>1n<<BigInt(j)),Pidx=new Map(P.map((v,i)=>[v,i])),needs=[],canNot=[],combined=[],rmPoints=[],req=[],pbitMap=new Map(Pbit.map((b,i)=>[b,i]));
 for(let i=0;i<L;i++){const a=tile[i],ids=[];let forbid=0n,force=0n,conf=conflict[i],pts=a.q;
  for(let j=0;j<P.length;j++){let b=tile[P[j]],d=pc(a.m&b.m&(a.v^b.v));if(d===1){ids.push(j);force|=Pbit[j];conf|=conflict[P[j]];pts|=b.q;}else if(d===0||d===2)forbid|=Pbit[j];}
  needs.push(force);canNot.push(forbid);combined.push(conf);rmPoints.push(pts);req.push(ids);}
 const must=P.map(()=>0n);for(let i=0;i<L;i++)for(let j of req[i])must[j]|=I[i];const reversed=canNot.map((bits,i)=>{let ss=0n;for(let t=bits;t;){let b=t&-t;t^=b;ss|=must[pbitMap.get(b)];}return ss;});
 const pAt=new Int32Array(N);for(let j of P){let b=tile[j];for(let x=0;x<N;x++)if((x&b.m)===b.v)pAt[x]=j;}
 let nodes=0,leaves=0,best=0,tally={},winners=[],path=[];
 function rec(available,left,blocked,spanned,rawScore,rem,spvol,nonBan){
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
function geometry(p,n){const N=2**n,L=Array(N).fill(-1),h=Array(n+1).fill(0),C=Array(n).fill(0),F=Array.from({length:n},()=>[0,0]),types=[0,0,0,0,0],d=new Uint8Array(N),k=z=>z?1+k(z&(z-1)):0;for(const [j,[m,v]]of p.entries()){h[k(m)]+=1<<(n-k(m));for(let x=0;x<N;x++)if((x&m)===v){if(L[x]!==-1)throw Error("overlap");L[x]=j;d[x]=k(m)}}if(L.includes(-1))throw Error("cover");for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){const a=+(L[x]!==L[x^(1<<i)]);C[i]+=a;for(let j=0;j<n;j++)if(j!==i)F[j][(x>>j)&1]+=a;for(let j=i+1;j<n;j++)if(!(x&(1<<j))){let u=x^(1<<i),v=x^(1<<j),w=u^(1<<j),b=+(L[v]!==L[w]),c=+(L[x]!==L[v]),d=+(L[u]!==L[w]),z=a+b+c+d;if(z===1||z===4||z===2&&a!=b&&c!=d)throw Error("forbidden");types[z]++}}return {tileCount:p.length,degreeHistogram:h,axisEdges:C,facets:F,faceCounts:types,edges:C.reduce((s,v)=>s+v,0)}}
const q8Reps=new Map(), sevenSeeds=[...code.values()].map(x=>x.p);
let nodes=0, candidates=0, irreducibleCandidates=0;
for(let start=1; start<sevenSeeds.length; start+=300){
 const chunks=eightIrreducibleExtensions(7,sevenSeeds,start,Math.min(start+300,sevenSeeds.length),255,280,40000000,false,(p,z,e)=>{
  candidates++; if(!irreducible(p,8))return; irreducibleCandidates++;
  const g=geometry(p,8); if(g.edges!==e)throw Error('physical edge mismatch');
  if(g.axisEdges.includes(0))return;
  const sym=partitionSymmetry(p,8);
  if(!q8Reps.has(sym.canonical))q8Reps.set(sym.canonical,{p,e,aut:sym.stabilizer});
 });
 nodes+=chunks.reduce((total,x)=>total+x.nodes,0);
}
const eightTight=[...q8Reps].sort((a,b)=>a[1].e-b[1].e||a[0].localeCompare(b[0])).map(([key,{p,e,aut}])=>{
 const g=geometry(p,8);const f=factorPrice(p,8);
 return {edges:e,tileCount:p.length,stabilizer:aut,labelled:(256*40320)/aut,degreeHistogram:g.degreeHistogram,faceCounts:g.faceCounts,cliques:f.cliques,weightExponent:f.exponent,equality:f.equality,canonical:key};
});
const eightIrreducibleCensus={nodes,candidates,irreducibleCandidates,tightOrbits:eightTight.length,
 labelled:eightTight.reduce((sum,x)=>sum+x.labelled,0),representatives:eightTight};
console.log(JSON.stringify({sevenIsometryClasses:code.size,sevenLabelled:labelled,sevenIrreducibleIncludingPadding:irreducibles,
 factorPrice:prices,sevenTightIrreducible:tightPrime.sort((a,b)=>a.edges-b.edges||a.tileCount-b.tileCount),small,q7Controls,eightIrreducibleCensus},null,2));
