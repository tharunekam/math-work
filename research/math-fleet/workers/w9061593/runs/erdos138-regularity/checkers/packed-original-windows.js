"use strict";
function run(){
 const mod=(a,p)=>(a%p+p)%p,ctr=(a,p)=>{const h=mod(a,p);return 2*h>p?h-p:h;};
 let diagonals=0,averages=0,gridChecks=0,positiveCovered=0,partitions=0,rectifiedSites=0,wrapCuts=0,balanceChecks=0;
 for(const p of [17,19,31])for(const q of [1,3,5])for(let variant=0;variant<3;variant++){
  const K=8,R=Math.floor(p/K),g=x=>(x*x+3*x+variant)%7<3?1:-1;
  const score=Array.from({length:p},(_,s)=>{let total=0;for(let pat=0;pat<256;pat++){let pr=1;for(let v=0;v<16;v++){let n=0;
    for(let i=0;i<4;i++)n+=(pat>>(2*i+((v>>i)&1)))&1;pr*=g(mod(s+q*n,p));}total+=pr;}
   if(total<0)throw Error('genuine diagonal negative');diagonals++;return total;});
  const nr=score.reduce((s,v)=>s+v,0),good=score.map(v=>2*p*v>=nr);let all=0,best=-1;
  for(let b=0;b<p;b++){let t=0;const covered=new Set();for(let j=0;j<R;j++){const start=mod(b+j*K*q,p);t+=good[start]?1:0;for(let i=0;i<K;i++){
    const u=mod(start+i*q,p);if(covered.has(u))throw Error('cyclic blocks overlap');covered.add(u);}}
   gridChecks++;all+=t;best=Math.max(best,t);}
  const count=good.filter(Boolean).length;if(all!==R*count||best*p<R*count)throw Error('lost translated grid mass');averages++;positiveCovered+=best*K;}
 for(const p of [23,37,59,83])for(let L=5;L<=Math.min(21,p-1);L+=2)for(let q=1;q<p;q++)for(let a=0;a<p;a+=7){
  const H=Math.ceil(Math.sqrt(L)),r=Array.from({length:H},(_,i)=>i+1).find(i=>Math.abs(ctr(i*q,p))*H<=p);
  if(!r)throw Error('Dirichlet missed short drift');const step=ctr(r*q,p),M=Math.floor(p/2),pieces=[];
  for(let t=0;t<r;t++){let seq=[];for(let j=t;j<L;j+=r)seq.push(mod(a+j*q,p));
   for(let o=0;o<seq.length;o+=H){let cur=[];for(const x of seq.slice(o,o+H)){
     if(cur.length&&(x-cur[cur.length-1]!==step||x>=M)){if(x-cur[cur.length-1]!==step)wrapCuts++;pieces.push(cur);cur=[];}if(x<M)cur.push(x);}
    if(cur.length)pieces.push(cur);}}
  const expected=Array.from({length:L},(_,i)=>mod(a+i*q,p)).filter(x=>x<M).sort((x,y)=>x-y),actual=pieces.flat().sort((x,y)=>x-y);
  if(actual.join(',')!==expected.join(',')||pieces.length>8*H)throw Error('invalid rectified partition');
  for(const P of pieces)for(let i=1;i<P.length;i++)if(P[i]-P[i-1]!==step)throw Error('not an ordinary progression');
  partitions++;rectifiedSites+=actual.length;
 }
 for(let M=20;M<100;M++)for(let q=1;q<=7;q++){const A=Array.from({length:M},(_,i)=>(i*i+q*i+3)%11<5?1:0),sz=A.reduce((s,v)=>s+v,0),D=[];
  for(let r=0;r<q;r++){let v=0;for(let i=r;i<M;i+=q)v+=M*A[i]-sz;D.push(v);}
  if(D.reduce((s,v)=>s+Math.abs(v),0)!==2*D.reduce((s,v)=>s+Math.max(0,v),0))throw Error('positive discrepancy');balanceChecks++;}
 return {actualDiagonalFourCubeScores:diagonals,exactGridAverageIdentities:averages,disjointGridChecks:gridChecks,genuineGoodSitesPacked:positiveCovered,
  cyclicWindowRectifications:partitions,ordinaryRetainedSites:rectifiedSites,nontrivialWrapCuts:wrapCuts,originalBalancedPositivityIdentities:balanceChecks};}
if(typeof module!=="undefined")console.log(JSON.stringify(run(),null,2));
