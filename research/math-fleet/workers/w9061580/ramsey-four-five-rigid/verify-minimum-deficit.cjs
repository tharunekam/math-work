'use strict';
function count(m){let n=0;while(m){m&=m-1;n++}return n}
function vertices(m){let out=[];while(m){let x=m&-m;out.push(31-Math.clz32(x));m-=x}return out}
function decode(line){const n=line.charCodeAt(0)-63,g=Array(n).fill(0);let k=0;for(let i=1;i<n;i++)for(let j=0;j<i;j++,k++)if((line.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6)&1){g[i]|=1<<j;g[j]|=1<<i}return g}
function edge(g,m){let z=0;for(let t=m;t;t&=t-1)z+=count(g[31-Math.clz32(t&-t)]&m);return z/2}
function triangles(g){return g.reduce((z,m)=>z+edge(g,m),0)/3}
function subgraph(g,m){const p=vertices(m);return p.map(i=>p.reduce((z,j,k)=>z|(((g[i]>>j)&1)<<k),0))}
function variance(g){return g.reduce((z,m)=>z+(count(m)-3)**2,0)}
function inputs(){const fs=require('fs'),path=require('path');return ['neighborhood-10.g6','antineighborhood-13.g6'].map(n=>fs.readFileSync(path.join(__dirname,n),'utf8').trim().split(/\n/).map(decode))}

function canonical(g){
 const n=g.length, classes=new Map();
 for(let i=0;i<n;i++){const d=count(g[i]);if(!classes.has(d))classes.set(d,[]);classes.get(d).push(i)}
 function refine(part) {
  for(;;){const masks=part.map(c=>c.reduce((z,i)=>z|1<<i,0)),out=[];
   for(const cell of part){ const bins=new Map();for(const v of cell){const key=masks.map(m=>String.fromCharCode(48+count(g[v]&m))).join('');if(!bins.has(key))bins.set(key,[]);bins.get(key).push(v)}for(const k of [...bins.keys()].sort())out.push(bins.get(k))}
   if(out.length===part.length)return out;part=out;
  }
 }
 function walk(part){part=refine(part);const j=part.findIndex(c=>c.length>1);
  if(j<0){const p=part.map(c=>c[0]);let k='';for(let i=1;i<n;i++)for(let l=0;l<i;l++)k+=(g[p[i]]>>p[l])&1;return k}
  let best=null;const cell=part[j];for(const v of cell){const k=walk([...part.slice(0,j),[v],cell.filter(w=>w!==v),...part.slice(j+1)]);if(best===null||k<best)best=k}return best
 }
 return walk([...classes.keys()].sort((a,b)=>a-b).map(d=>classes.get(d)))
}

function maps(g,h) {
  const n=g.length,gd=g.map(count),hd=h.map(count),p=Array(n).fill(-1),out=[];
  if(n!==h.length)return out;
  const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>hd.filter(x=>x===gd[a]).length-hd.filter(x=>x===gd[b]).length);
  function visit(k,used) {
    if(k===n){out.push(p.slice());return}
    const x=order[k];
    for(let y=0;y<n;y++)if(!(used>>y&1)&&gd[x]===hd[y]){
      let ok=true;for(let j=0;j<k;j++){const i=order[j];if(((g[x]>>i)^(h[y]>>p[i]))&1){ok=false;break}}
      if(ok){p[x]=y;visit(k+1,used|1<<y)}
    }
  }
  visit(0,0);return out
}
function table(g) {
 const n=g.length,size=1<<n,pop=new Uint8Array(size),edges=new Uint8Array(size),tri=new Uint8Array(size),ind3=new Uint8Array(size),enc=new Uint32Array(size);
 for(let x=1;x<size;x++){const i=31-Math.clz32(x),t=x^(1<<i),nei=t&g[i],co=t&~g[i];
  pop[x]=pop[t]+1;edges[x]=edges[t]+count(nei);tri[x]=tri[t]||edges[nei]>0;ind3[x]=ind3[t]||2*edges[co]<pop[co]*(pop[co]-1);
  if(pop[x]<=8){let m=0,j=0;for(let z=t;z;z&=z-1){if(g[i]&(z&-z))m|=1<<j;j++}enc[x]=enc[t]+m*(2**(j*(j-1)/2))}
 }
 return {pop,edges,tri,ind3,enc}
}
function canonicalLabel(){const cache=new Map;return (g,m)=>{const h=subgraph(g,m);let k=0;for(let i=1;i<h.length;i++)for(let j=0;j<i;j++)if(h[i]>>j&1)k+=2**(i*(i-1)/2+j);const key=h.length+':'+k;if(!cache.has(key))cache.set(key,canonical(h));return cache.get(key)}}
function labeledSignatures(classes,n) {
 const enc=new Map; for(const [name,g] of classes){const p=[];
  function visit(used,word){const i=p.length;if(i===n){enc.set(word,name);return}
   for(let v=0;v<n;v++)if(!(used>>v&1)){let next=word;for(let j=0;j<i;j++)if(g[v]>>p[j]&1)next+=2**(i*(i-1)/2+j);p.push(v);visit(used|1<<v,next);p.pop()}}
  visit(0,0)
 }return enc
}
function catalogData(A,B) {
 const label=canonicalLabel(),types=Array.from({length:5},()=>new Map),parts=new Map;
 for(const g of A){
  for(let i=0;i<10;i++){const d=count(g[i]),m=1023&~(g[i]|1<<i);types[d].set(label(g,m),subgraph(g,m))}
  for(let m=0;m<1024;m++)if(count(m)>=4&&count(m)<=8){const l=label(g,m),r=label(g,1023^m);if(!parts.has(l))parts.set(l,new Set);parts.get(l).add(r)}
 }
 const labeled=types.map((v,i)=>i?labeledSignatures(v,9-i):null);
 const ix=new Map,tb=B.map(triangles);
 for(let b=0;b<B.length;b++){const g=B[b],tab=table(g);for(let m=0;m<8192;m++)if(tab.pop[m]===8&&!tab.tri[m]){
  const l=labeled[1].get(tab.enc[m]);if(l===undefined)continue;const key=l+':'+label(g,8191^m);if(!ix.has(key))ix.set(key,[]);ix.get(key).push(8192*b+m)
 }}return {label,labeled,parts,ix,tb}
}
function prepare(A,B,D){
 const ta=table(A),tb=table(B),rows=A.map(m=>{const d=count(m),out=[];for(let x=0;x<8192;x++)if(tb.pop[x]===9-d&&!tb.tri[x]&&D.labeled[d].has(tb.enc[x])&&tb.edges[x]+d<=15)out.push(x);return out});
 const valid=Array(1024).fill(null);for(let x=0;x<1024;x++){if(ta.pop[x]<2||ta.pop[x]>6)continue;const neg=1023^x;let ok=true;for(let w=neg;w;w&=w-1){const v=31-Math.clz32(w&-w);if(ta.ind3[neg&~(A[v]|1<<v)]){ok=false;break}}if(ok)valid[x]=D.label(A,x)}
 const cols=B.map(nb=>{const req=D.parts.get(D.label(B,nb)),out=[];if(req)for(let x=0;x<1024;x++)if(count(nb)+ta.pop[x]===10&&valid[x]!==null&&req.has(valid[x]))out.push(x);return out});
 return {A,B,ta,tb,rows,cols,t:triangles(B)}
}
function enumerateFrames(P,allB,D,cb,window=null) {
 const {A,B,tb}=P,u=A.findIndex(v=>count(v)===1);if(u<0)throw Error('requires a degree-one marked vertex');
 const z=31-Math.clz32(A[u]),R=1023^(1<<u|1<<z),ri=vertices(R),rGraph=subgraph(A,R),rSig=D.label(A,R),seen=new Set;
 const stat={rows:0,sourceSubsets:0,coreEmbeddings:0,paired:0,framed:0};
 for(let S=0;S<8192;S++)if(tb.pop[S]===8&&D.labeled[1].has(tb.enc[S])){
  const order=stat.rows++;if(window&&(order<window[0]||order>=window[1]))continue;
  const W=8191^S,wi=vertices(W),ws=subgraph(B,W),key=rSig+':'+D.label(B,W),zOptions=[];
  for(let m=S;;m=(m-1)&S){if(tb.pop[m]===14-tb.edges[S]&&tb.edges[m]===0)zOptions.push(m);if(!m)break}
  for(const code of D.ix.get(key)||[]){stat.sourceSubsets++;
   const F=allB[Math.floor(code/8192)],r=code%8192,w=8191^r,wr=vertices(w),rr=vertices(r);
   const wMaps=maps(subgraph(F,w),ws).filter(p=>wr.every((j,k)=>{const i=wi[p[k]],v=10-count(B[i])-count(F[j])+count(B[i]&W);return v===0||v===1}));
   if(!wMaps.length)continue;const rMaps=maps(subgraph(F,r),rGraph);
   for(const h of wMaps){let zw=0;for(let i=0;i<wr.length;i++){const k=wi[h[i]];if(10-count(B[k])-count(F[wr[i]])+count(B[k]&W))zw|=1<<k}
    for(const f of rMaps){stat.coreEmbeddings++;const rowW=Array(10).fill(0);rowW[z]=zw;for(let i=0;i<rr.length;i++)for(let j=0;j<wr.length;j++)if(F[rr[i]]>>wr[j]&1)rowW[ri[f[i]]]|=1<<wi[h[j]];
     const identity=S+'|'+rowW.join(',');if(seen.has(identity))continue;seen.add(identity);stat.paired++;
     for(const m of zOptions){const xz=zw|m;if(count(xz)!==9-count(A[z]))continue;stat.framed++;cb({u,z,R,S,W,xz,rowW})}
    }
   }
  }
 }
 return stat
}
function physical(rows,A,B){
 const g=Array(24).fill(0);g[0]=2046;for(let i=0;i<10;i++)g[i+1]=1|(A[i]<<1)|(rows[i]<<11);
 for(let j=0;j<13;j++){let m=B[j]<<11;for(let i=0;i<10;i++)if(rows[i]>>j&1)m|=1<<(i+1);g[j+11]=m}
 if(g.some(m=>count(m)!==10||edge(g,m)!==15))return false;
 function found(mask,k,blue){if(k===0)return true;while(count(mask)>=k){const bit=mask&-mask,i=31-Math.clz32(bit);mask-=bit;if(found(mask&(blue?~g[i]:g[i]),k-1,blue))return true}return false}
 return !found(0xffffff,4,false)&&!found(0xffffff,5,true)
}
function checkRows(P,rd,cd,out){
 const rows=Array(10).fill(0);function visit(open,cols){out.nodes++;if(!open){out.physicalLeaves++;if(physical(rows,P.A,P.B))out.solutions++;return}
  let best=-1,choices=null;for(let q=open;q;q&=q-1){const i=31-Math.clz32(q&-q);let on=0,off=0;
   for(let b=0;b<13;b++){let bits=0;for(const m of cols[b]){bits|=1<<(m>>i&1);if(bits===3)break}if(bits===1)off|=1<<b;if(bits===2)on|=1<<b}
   const opt=rd[i].filter(m=>(m&on)===on&&!(m&off));if(!opt.length)return;if(choices===null||opt.length<choices.length){best=i;choices=opt}}
  for(const m of choices){const nc=cols.map((ys,j)=>ys.filter(c=>(c>>best&1)===(m>>j&1)));if(nc.some(a=>!a.length))continue;rows[best]=m;visit(open^(1<<best),nc)}
 }visit(1023,cd)
}
function frameSearch(P){
 const {A,B,rows,cols,ta,tb}=P,knownCols=cols.map(x=>new Set(x)),knownRows=rows.map(x=>new Set(x)),cache=new Map,out={frames:0,coreRejected:0,fullFrames:0,postUnion:0,nodes:0,physicalLeaves:0,solutions:0};
 function pair(x,y,adj,cap,U,tab){const z=x&y;return tab.pop[z]<=cap&&(adj?tab.edges[z]===0:!tab.ind3[U&~(x|y)])}
 let previous=null,core=null;
 function first(F){
  const {u,z,R,S,W,rowW}=F,wi=vertices(W),si=vertices(S),ri=vertices(R),cw=Array(13).fill(0),rd=Array(10);
  for(const j of wi){let m=0;for(let i=0;i<10;i++)if(rowW[i]>>j&1)m|=1<<i;cw[j]=m;if(!knownCols[j].has(m))return null}
  for(let i=0;i<wi.length;i++)for(let j=0;j<i;j++){const a=wi[i],b=wi[j],adj=B[a]>>b&1;if(!pair(cw[a],cw[b],adj,(adj?4:6)-count(B[a]&B[b]),1023,ta))return null}
  if(!cache.has(S))cache.set(S,rows.map(opt=>{let o={};for(const m of opt)(o[m&W]??=[]).push(m);return o}));
  const masks=cache.get(S);for(const a of ri){rd[a]=masks[a][rowW[a]];if(!rd[a])return null}rd[u]=[S];return{wi,si,ri,rd,cw}
 }
 return {out,accept:F=>{out.frames++;if(previous!==F.rowW){previous=F.rowW;core=first(F)}if(!core){out.coreRejected++;return}
  if(!knownRows[F.z].has(F.xz))return;out.fullFrames++;const {wi,si,ri,cw}=core,{u,z,xz}=F,rd=core.rd.slice(),cd=cols.slice();rd[z]=[xz];
  for(const a of ri){const adj=A[a]>>z&1,max=(adj?3:5)-count(A[a]&A[z]);rd[a]=rd[a].filter(m=>pair(m,xz,adj,max,8191,tb));if(!rd[a].length)return}
  for(const b of wi)cd[b]=[cw[b]];
  for(const b of si){let ys=cd[b].filter(m=>(m>>u&1)&&(m>>z&1)===(xz>>b&1));for(const w of wi){const e=B[b]>>w&1,lim=(e?4:6)-count(B[b]&B[w]);ys=ys.filter(m=>pair(m,cw[w],e,lim,1023,ta));if(!ys.length)return}cd[b]=ys}
  let lo=0,hi=0;for(const opt of rd){let min=50,max=0;for(const m of opt){min=Math.min(min,tb.edges[m]);max=Math.max(max,tb.edges[m])}lo+=min;hi+=max}
  if(90-2*P.t<lo||90-2*P.t>hi)return;out.postUnion++;checkRows(P,rd,cd,out)
 }}
}
function runCase(A,B,D,a,b,window){
 const P=prepare(A[a],B[b],D),solver=frameSearch(P),geometry=enumerateFrames(P,B,D,solver.accept,window);
 return{root:[a,b],D:2*P.t-30-variance(P.A),geometry,search:solver.out}
}

if(require.main===module){
const [A,B]=inputs(),D=catalogData(A,B),args=process.argv.slice(2).map(Number),a=args[0]??44,b=args[1]??4430;
const result=runCase(A,B,D,a,b,args.length>=4?[args[2],args[3]]:null);
if(result.search.solutions!==0)throw Error('a physical witness requires inspection');
if(a===44&&b===4430&&args.length<4){const assert=require('assert/strict');assert.equal(result.geometry.framed,2902152);assert.equal(result.search.postUnion,165356);assert.equal(result.search.nodes,287204);assert.equal(result.search.physicalLeaves,3980)}
console.log(JSON.stringify(result));
}
module.exports = {count,vertices,subgraph,maps,table,inputs,catalogData,prepare,variance,physical,checkRows,runCase};
