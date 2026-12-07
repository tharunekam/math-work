'use strict';
const {count,vertices,subgraph,maps,inputs,catalogData,prepare,variance}=require('./verify-minimum-deficit.cjs');
const {sideIndex,frameSearchTwo}=require('./verify-codegree-two.cjs');
function fastFramesTwo(P,allB,D,ix,accept,choose=null){
 const {A,B,tb}=P;
 const opt=A.map((m,i)=>count(m)===2?i:-1).filter(i=>i!==-1);
 const scores=opt.map(u=>{const R=1023^(A[u]|1<<u),label=D.label(A,R);return P.rows[u].reduce((acc,S)=>acc+(ix.get(label+':'+D.label(B,8191^S))||[]).length,0)});
 const u=opt[scores.indexOf(Math.min(...scores))],Z=vertices(A[u]),[z,h]=Z,R=1023^(A[u]|1<<u),ri=vertices(R),rGraph=subgraph(A,R),rSig=D.label(A,R),allowed=P.cols.map(cs=>new Set(cs));
 const stats={u,rootScores:scores,sChoices:P.rows[u].length,sourceRows:0,coreEmbeddings:0,uniqueCores:0,frames:0};
 for(const [si,S]of P.rows[u].entries()){if(choose&&(si<choose[0]||si>=choose[1]))continue;const seen=new Set,W=8191^S,wi=vertices(W),ws=subgraph(B,W),key=rSig+':'+D.label(B,W),zS=[];
  for(let m=S;;m=(m-1)&S){if(tb.edges[m]===0)zS.push(m);if(!m)break}
  const validS=[z,h].map(i=>{const m=new Map;for(const x of P.rows[i])if(!tb.edges[x&S]){const w=x&W;if(!m.has(w))m.set(w,[]);m.get(w).push(x)}return m}),indCounts=Array(8).fill(0);for(const x of zS)indCounts[tb.pop[x]]++;
  const possibleW=ri.map(i=>new Set(P.rows[i].map(m=>m&W)));
  for(const code of ix.get(key)||[]){stats.sourceRows++;
   const G=allB[Math.floor(code/8192)],rr=code%8192,ww=8191^rr,wr=vertices(ww),rp=vertices(rr);
   const wm=maps(subgraph(G,ww),ws).filter(p=>wr.every((j,k)=>{const i=wi[p[k]],v=10-count(B[i])-count(G[j])+count(B[i]&W);return v>=0&&v<=2}));if(!wm.length)continue;
   const rm=maps(subgraph(G,rr),rGraph);
   for(const wmap of wm){let ones=0,both=0;for(let j=0;j<wr.length;j++){const i=wi[wmap[j]],v=10-count(B[i])-count(G[wr[j]])+count(B[i]&W);if(v===1)ones|=1<<i;if(v===2)both|=1<<i}
    for(const rmap of rm){stats.coreEmbeddings++;const fixed=Array(10).fill(0);for(let i=0;i<rp.length;i++)for(let j=0;j<wr.length;j++)if(G[rp[i]]>>wr[j]&1)fixed[ri[rmap[i]]]|=1<<wi[wmap[j]];
     const id=S+'|'+ones+'|'+both+'|'+fixed.join(',');if(seen.has(id))continue;seen.add(id);stats.uniqueCores++;const canR=ri.every((i,k)=>possibleW[k].has(fixed[i])),cw=wi.map(j=>ri.reduce((m,i)=>m|(((fixed[i]>>j)&1)<<i),0));
     for(let wz=ones;;wz=(wz-1)&ones){const wh=(ones^wz)|both,zw=wz|both,needZ=9-count(A[z])-count(zw),needH=9-count(A[h])-count(wh);
      if(needZ+needH===13-tb.edges[S]&&needZ>=0&&needH>=0){fixed[z]=zw;fixed[h]=wh;
       stats.frames+=(indCounts[needZ]||0)*(indCounts[needH]||0);const zs=validS[0].get(zw),hs=validS[1].get(wh);if(canR&&zs&&hs&&wi.every((j,k)=>allowed[j].has(cw[k]|((zw>>j&1)<<z)|((wh>>j&1)<<h))))for(const xz of zs)for(const xh of hs)accept({u,Z,R,S,W,fixed,xz,xh})}
      if(!wz)break
     }
    }
   }
  }
 }
 return stats
}

if(require.main===module){
 const [A,B]=inputs(),D=catalogData(A,B),ix=sideIndex(B,D,2),args=process.argv.slice(2).map(Number),a=args[0]??70,b=args[1]??4430;
 const P=prepare(A[a],B[b],D),s=frameSearchTwo(P),geometry=fastFramesTwo(P,B,D,ix,s.accept,args.length>=4?args.slice(2,4):null);
 if(s.out.solutions!==0)throw Error('Physical witness found');
 console.log(JSON.stringify({root:[a,b],D:2*P.t-30-variance(P.A),geometry,search:s.out}));
}
module.exports={fastFramesTwo};
