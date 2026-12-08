'use strict';
const {oneFixedWords}=require('./five-circular-eight-three-one-fixed.js'),{twoFixedWords}=require('./five-circular-eight-three-two-fixed.js'),{S,int,frac,plus,minus,neg,twice,times,over,radical}=require('./six-higher-model-nine-real-census.js'),{square,dist,divide}=require('./six-higher-model-one-real-intervals.js');
const add=(a,b)=>a.map((x,i)=>plus(x,b[i])),scale=(a,b)=>a.map(x=>times(x,b)),dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1]));
function distinctSites(A,kind,w){
 const D=[dist(A[0],A[1]),dist(A[2],A[3]),dist(A[0],A[3]),dist(A[0],A[2])],weights=[A[2][1],neg(A[2][1]),neg(A[0][1]),A[0][1]];
 let labels;
 if(kind==='full')labels=w;else if(kind==='one')labels=[4+w[1],4+w[2],4+w[3],w[0]];else{const [mode,a,b,c,d]=w;labels=mode?[a,4+c,b,4+d]:[a,b,4+c,4+d];}
 let U=[int(0),int(0)],rhs=int(0);
 for(let i=0;i<4;i++){const L=labels[i];if(L<4)rhs=plus(rhs,times(weights[i],D[L]));else{rhs=plus(rhs,twice(weights[i]));U=add(U,scale(A[L-4],weights[i]));}}
 const t=frac(rhs,2n),n=plus(square(U[0]),square(U[1]));if(n[0]<=0n)return null;
 const q=radical(minus(n,square(t)));if(!q)return [];
 const out=[],ux=U[0],uy=U[1],py=twice(twice(A[0][1])),dx=twice(twice(minus(A[2][0],A[0][0]))),div=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null;
 for(const y of [q,neg(q)]){const R=[divide(minus(times(t,ux),times(y,uy)),n),divide(plus(times(t,uy),times(y,ux)),n)],H=[...D,...A.map(a=>dist(a,R))],L=labels.map(i=>H[i]);const xx=div(minus(plus(L[0],L[1]),plus(L[2],L[3])),dx),yy=div(minus(L[1],L[0]),py);if(!xx||!yy)return null;const X=[xx,yy];
 if(!L.every((v,i)=>over(v,dist(X,A[i])))||!H.some(v=>over(v,dist(X,R))))continue;out.push(R);}
 return out;
}
function bank(kind){return kind==='one'?oneFixedWords():twoFixedWords();}
module.exports={distinctSites,bank};
