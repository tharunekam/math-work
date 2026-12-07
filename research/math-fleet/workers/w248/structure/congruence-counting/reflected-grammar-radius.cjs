'use strict';
const {sparseShapes}=require('./verify-terminal-through-32.cjs');
// Retain the furthest occupied edge in the rooted hexagon grammar. Both
// child multipliers ST and (ST)^2 have projective word length at most two.
function bound(K,cap,wc,cutoff){
 const G=sparseShapes(Math.floor(K/2)+1),memo=new Map(),results={};
 const radius=(s,k,c,root=false)=>{
  if(!k)return -Infinity;
  const key=[s,k,c,root].join();if(memo.has(key))return memo.get(key);
  const [a,b,x,y]=G.states[s];let d=-Infinity;
  for(const [q,l,i,v,r,j,w] of G.options(s,k,c)){
   const [C,,,F]=G.states[q.mask];if(root&&(x!==F||y!==C))continue;
   d=Math.max(d,a?0:-Infinity,b?1:-Infinity,2+radius(l,i,v),2+radius(r,j,w));
  }
  memo.set(key,d);return d;
 };
 const I=[1,0,0,1],S=[0,1,-1,0],Ts=[[1,-1,0,1],[1,1,0,1]],can=A=>A.find(x=>x)<0?A.map(x=>-x):A;
 const mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
 const cache=new Map(),memoHeight=new Map();
 const height=A=>{let k=A.join();if(!memoHeight.has(k))memoHeight.set(k,wc(A).projectiveHeight);return memoHeight.get(k);};
 function search(s,k,c,root,sg,prefix){
  if(!k)return -Infinity;
  const h=height(prefix),upper=h+radius(s,k,c,root);
  if(upper<cutoff)return upper;
  const key=[s,k,c,root,sg,prefix].join();if(cache.has(key))return cache.get(key);
  const [a,b,x,y]=G.states[s],t=Ts[(sg+1)/2],f=mul(S,t),v=mul(f,f);
  let best=-Infinity;
  for(const [q,l,i,z,r,j,w]of G.options(s,k,c)){
   const [C,,,F]=G.states[q.mask];if(root&&(x!==F||y!==C))continue;
   best=Math.max(best,a?h:-Infinity,b?height(mul(prefix,S)):-Infinity,
    search(l,i,z,false,-sg,mul(prefix,f)),search(r,j,w,false,-sg,mul(prefix,v)));
  }
  cache.set(key,best);return best;
 }
 const save=(c,r)=>{if(Number.isFinite(r))results[c]=Math.max(results[c]??-1,r);};
 if(K%2){for(const s of [8,9,10,11])for(let c=1;2*c-2<=cap;c++)save(2*c-2,wc?search(s,(K+1)/2,c,true,1,I):radius(s,(K+1)/2,c,true));return results;}
 for(const a of [0,1])for(const x of [0,1])for(const y of [0,1]){
  const h=a?2:x+y;for(let c=1;2*c-h<=cap;c++)save(2*c-h,wc?search(12*a+2*x+y,K/2+a,c,true,1,I):radius(12*a+2*x+y,K/2+a,c,true));
 }
 const params=(a,i)=>{let out=[];for(const C of [0,1])for(const D of [0,1]){
  if(!i&&(C||D))continue;const state=8*C+4*D+2*a+D;
  for(let c=0;2*c<=cap;c++)if(G.count(state,i,c))out.push({C,c,state,r:radius(state,i,c)});
 }return out;};
 for(const a of [0,1])for(let i=0;i<=K/2-a;i++){
  const j=K/2-a-i;
  for(const x of params(a,i))for(const y of params(a,j)){
   if(!a&&i&&j&&!(x.C&&y.C))continue;const c=2*(x.c+y.c)+(a||x.C||y.C?2:0);if(c>cap)continue;
   if(!wc){save(c,Math.max(a?1:-Infinity,3+x.r,3+y.r));continue;}
   // In the swapped case S*reflection(X) has the height of S*X.
   let best=a?1:-Infinity;
   for(const anchor of [I,S]){
    best=Math.max(best,search(x.state,i,x.c,false,-1,mul(anchor,mul(S,Ts[1]))),
     search(y.state,j,y.c,false,1,mul(anchor,mul(S,Ts[0]))));
   }
   save(c,best);
  }
 }
 return results;
}
if(require.main===module)(async()=>{
 const {integralSignedWordCounts}=await import(process.env.W248_WORDS||'../../geometry/signed-integral-word-counts.mjs');
 console.log(JSON.stringify(bound(+process.argv[2],+process.argv[3],integralSignedWordCounts,+process.argv[4]||27)));
})().catch(e=>{console.error(e);process.exitCode=1;});
module.exports={bound};
