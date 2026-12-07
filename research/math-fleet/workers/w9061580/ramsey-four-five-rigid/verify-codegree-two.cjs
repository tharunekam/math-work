'use strict';
const {count,vertices,subgraph,maps,table,inputs,catalogData,prepare,variance,checkRows}=require('./verify-minimum-deficit.cjs');
function sideIndex(B,D,k){const ix=new Map;for(let b=0;b<B.length;b++){const g=B[b],s=table(g);for(let m=0;m<8192;m++)if(s.pop[m]===9-k&&!s.tri[m]){const r=D.labeled[k].get(s.enc[m]);if(r===undefined)continue;const key=r+':'+D.label(g,8191^m);if(!ix.has(key))ix.set(key,[]);ix.get(key).push(8192*b+m)}}return ix}
function framesTwo(P,allB,D,ix,accept,choose=null){
 const {A,B,tb}=P;
 const opt=A.map((m,i)=>count(m)===2?i:-1).filter(i=>i!==-1);
 const scores=opt.map(u=>{const R=1023^(A[u]|1<<u),label=D.label(A,R);return P.rows[u].reduce((acc,S)=>acc+(ix.get(label+':'+D.label(B,8191^S))||[]).length,0)});
 const u=opt[scores.indexOf(Math.min(...scores))],Z=vertices(A[u]),[z,h]=Z,R=1023^(A[u]|1<<u),ri=vertices(R),rGraph=subgraph(A,R),rSig=D.label(A,R),seen=new Set;
 const stats={u,rootScores:scores,sChoices:P.rows[u].length,sourceRows:0,coreEmbeddings:0,uniqueCores:0,frames:0};
 for(const [si,S]of P.rows[u].entries()){if(choose&&(si<choose[0]||si>=choose[1]))continue;const W=8191^S,wi=vertices(W),ws=subgraph(B,W),key=rSig+':'+D.label(B,W),zS=[];
  for(let m=S;;m=(m-1)&S){if(tb.edges[m]===0)zS.push(m);if(!m)break}
  for(const code of ix.get(key)||[]){stats.sourceRows++;
   const G=allB[Math.floor(code/8192)],rr=code%8192,ww=8191^rr,wr=vertices(ww),rp=vertices(rr);
   const wm=maps(subgraph(G,ww),ws).filter(p=>wr.every((j,k)=>{const i=wi[p[k]],v=10-count(B[i])-count(G[j])+count(B[i]&W);return v>=0&&v<=2}));if(!wm.length)continue;
   const rm=maps(subgraph(G,rr),rGraph);
   for(const wmap of wm){let ones=0,both=0;for(let j=0;j<wr.length;j++){const i=wi[wmap[j]],v=10-count(B[i])-count(G[wr[j]])+count(B[i]&W);if(v===1)ones|=1<<i;if(v===2)both|=1<<i}
    for(const rmap of rm){stats.coreEmbeddings++;const fixed=Array(10).fill(0);for(let i=0;i<rp.length;i++)for(let j=0;j<wr.length;j++)if(G[rp[i]]>>wr[j]&1)fixed[ri[rmap[i]]]|=1<<wi[wmap[j]];
     const id=S+'|'+ones+'|'+both+'|'+fixed.join(',');if(seen.has(id))continue;seen.add(id);stats.uniqueCores++;
     for(let wz=ones;;wz=(wz-1)&ones){const wh=(ones^wz)|both,zw=wz|both,needZ=9-count(A[z])-count(zw),needH=9-count(A[h])-count(wh);
      if(needZ+needH===13-tb.edges[S]&&needZ>=0&&needH>=0){fixed[z]=zw;fixed[h]=wh;
       for(const zs of zS)if(tb.pop[zs]===needZ)for(const hs of zS)if(tb.pop[hs]===needH){stats.frames++;accept({u,Z,R,S,W,fixed,xz:zw|zs,xh:wh|hs})}}
      if(!wz)break
     }
    }
   }
  }
 }
 return stats
}

function frameSearchTwo(P,cornerIndex=null,triangleGate=null){
 const {A,B,rows,cols,ta,tb}=P,knownCols=cols.map(x=>new Set(x)),knownRows=rows.map(x=>new Set(x)),cache=new Map,out={frames:0,coreRejected:0,fullFrames:0,postUnion:0,nodes:0,physicalLeaves:0,solutions:0};
 function pair(x,y,adj,cap,U,tab){const z=x&y;return tab.pop[z]<=cap&&(adj?tab.edges[z]===0:!tab.ind3[U&~(x|y)])}
 let previous=null,previousZ=-1,core=null;
 function first(F){
  const {u,R,S,W,fixed:rowW}=F,wi=vertices(W),si=vertices(S),ri=vertices(R),cw=Array(13).fill(0),rd=Array(10);
  for(const j of wi){let m=0;for(let i=0;i<10;i++)if(rowW[i]>>j&1)m|=1<<i;cw[j]=m;if(!knownCols[j].has(m))return null}
  for(let i=0;i<wi.length;i++)for(let j=0;j<i;j++){const a=wi[i],b=wi[j],adj=B[a]>>b&1;if(!pair(cw[a],cw[b],adj,(adj?4:6)-count(B[a]&B[b]),1023,ta))return null}
  if(!cache.has(S))cache.set(S,rows.map(opt=>{let o={};for(const m of opt)(o[m&W]??=[]).push(m);return o}));
  const masks=cache.get(S);for(const a of ri){rd[a]=masks[a][rowW[a]];if(!rd[a])return null}rd[u]=[S];return{wi,si,ri,rd,cw}
 }
 return {out,accept:F=>{out.frames++;if(previous!==F.fixed || previousZ!==F.fixed[F.Z[0]]){previous=F.fixed;previousZ=F.fixed[F.Z[0]];core=first(F)}if(!core){out.coreRejected++;return}
  const [z,h]=F.Z;if(!knownRows[z].has(F.xz)||!knownRows[h].has(F.xh))return;out.fullFrames++;const {wi,si,ri,cw}=core,{u,xz,xh}=F,rd=core.rd.slice(),cd=cols.slice();rd[z]=[xz];rd[h]=[xh];if(!pair(xz,xh,0,5-count(A[z]&A[h]),8191,tb))return;
  for(const a of ri){const adj=A[a]>>z&1,max=(adj?3:5)-count(A[a]&A[z]);const adjH=A[a]>>h&1,capH=(adjH?3:5)-count(A[a]&A[h]);rd[a]=rd[a].filter(m=>pair(m,xz,adj,max,8191,tb)&&pair(m,xh,adjH,capH,8191,tb));if(!rd[a].length)return}
  for(const b of wi)cd[b]=[cw[b]];
  for(const b of si){let ys=cd[b].filter(m=>(m>>u&1)&&(m>>z&1)===(xz>>b&1)&&(m>>h&1)===(xh>>b&1));for(const w of wi){const e=B[b]>>w&1,lim=(e?4:6)-count(B[b]&B[w]);ys=ys.filter(m=>pair(m,cw[w],e,lim,1023,ta));if(!ys.length)return}cd[b]=ys}
  let lo=0,hi=0;for(const opt of rd){let min=50,max=0;for(const m of opt){min=Math.min(min,tb.edges[m]);max=Math.max(max,tb.edges[m])}lo+=min;hi+=max}
  if(90-2*P.t<lo||90-2*P.t>hi)return;out.postUnion++;const tr=triangleGate?triangleGate(P,rd,cd):{rows:rd,cols:cd};if(!tr)return;if(triangleGate)out.triangleFrames=(out.triangleFrames||0)+1;if(cornerIndex) require('./verify-two-corners.cjs').checkTwoCorners(P,F,tr.rows,tr.cols,out,cornerIndex);else checkRows(P,tr.rows,tr.cols,out)
 }}
}

function runTwo(A,B,D,ix,a,b,range=null){
 const P=prepare(A[a],B[b],D),s=frameSearchTwo(P);
 const geometry=framesTwo(P,B,D,ix,s.accept,range);
 return {root:[a,b],D:2*P.t-30-variance(P.A),geometry,search:s.out};
}
if(require.main===module){
 const [A,B]=inputs(),D=catalogData(A,B),ix=sideIndex(B,D,2),args=process.argv.slice(2).map(Number);
 const r=runTwo(A,B,D,ix,args[0]??70,args[1]??4430,args.length>=4?args.slice(2,4):null);
 if(r.search.solutions!==0)throw Error('Physical witness found');
 console.log(JSON.stringify(r));
}
module.exports={runTwo,sideIndex,frameSearchTwo};
