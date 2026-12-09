'use strict';
const S=1<<20;
const one=[S,S],zero=[0,0],two=[2*S,2*S],four=[4*S,4*S];
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],minus=(x,y)=>[x[0]-y[1],x[1]-y[0]];
const times=(x,y)=>{const a=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];
 if(!a.every(Number.isSafeInteger))throw Error('inexact interval product');
 return [Math.floor(Math.min(...a)/S),Math.ceil(Math.max(...a)/S)];};
const scale=(x,k)=>k<0?[k*x[1],k*x[0]]:[k*x[0],k*x[1]];
const square=x=>{const a=x[0]*x[0],b=x[1]*x[1];if(!Number.isSafeInteger(a)||!Number.isSafeInteger(b))throw Error('inexact interval square');
 return [x[0]<=0&&x[1]>=0?0:Math.floor(Math.min(a,b)/S),Math.ceil(Math.max(a,b)/S)];};
function isqrt(x){if(!Number.isSafeInteger(x)||x<0)throw Error('invalid radicand');
 let r=Math.floor(Math.sqrt(x));while(r*r>x)r--;while((r+1)*(r+1)<=x)r++;return r;}
const sqrt=x=>{const a=isqrt(Math.max(0,x[0])*S),v=Math.max(0,x[1])*S,b=isqrt(v);return [a,b*b===v?b:b+1];};
function floordiv(a,b){let q=Math.floor(a/b);while(q*b>a)q--;while((q+1)*b<=a)q++;return q;}
const cap=(a,b)=>[Math.max(a[0],b[0]),Math.min(a[1],b[1])],ok=a=>a[0]<=a[1],over=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
const dist=(a,b)=>plus(square(minus(a[0],b[0])),square(minus(a[1],b[1])));
const id=Array.from({length:7},()=>[]),pairs=[];
for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){id[i][j]=id[j][i]=pairs.length;pairs.push([i,j]);}
function canonical(w){
 const alph=[...new Set(w)].sort(),rank=[...w].map(x=>alph.indexOf(x)+1);
 const f=Array.from({length:7},(_,i)=>i).find(v=>pairs.every(([a,b],i)=>rank[i]===rank[id[(2*v-a+14)%7][(2*v-b+14)%7]]));
 if(f===undefined)throw Error('mirror axis missing');
 return pairs.map(([a,b])=>rank[id[(f+a)%7][(f+b)%7]]).join('');
}
function pins(a,b){
 const x1=sqrt(minus(four,square(a))),x2=minus(x1,sqrt(minus(four,square(plus(a,b))))),x3=plus(x2,sqrt(minus(four,square(plus(b,one)))));
 return [[zero,zero],[x2,b],[x3,one],[x1,a],[x1,scale(a,-1)],[x3,scale(one,-1)],[x2,scale(b,-1)]];
}
function ranks(w,a,b){
 const p=pins(a,b),n=Math.max(...w),L=Array.from({length:n+1},()=>[0,4*S]);L[n]=four;
 for(let i=0;i<pairs.length;i++){const [v,u]=pairs[i],k=w[i];L[k]=cap(L[k],dist(p[v],p[u]));if(!ok(L[k]))return null;}
 for(let i=2;i<=n;i++){L[i][0]=Math.max(L[i][0],L[i-1][0]);if(!ok(L[i]))return null;}
 for(let i=n-1;i;i--){L[i][1]=Math.min(L[i][1],L[i+1][1]);if(!ok(L[i]))return null;}
 return {p,L};
}
function admitsFour(p,L,allow=()=>true,fresh=-1,need=4){
 const x=p[2][0];if(x[0]<S/16)return true;
 const v=L.slice(1,-1),up=floordiv(S*S,4*x[0]),inv=[floordiv(S*S,4*x[1]),up+(up*4*x[0]===S*S?0:1)],C=scale(plus(square(x),one),2),bounds=[-2*S,2*S],found=[];
 for(let i=0;i<v.length;i++)for(let j=0;j<v.length;j++)for(let k=0;k<=j;k++){
  if(!allow(i,j,k))continue;
  const a=v[i],b=v[j],c=v[k],yb=minus(c,b),Y=cap([Math.floor(yb[0]/4),Math.ceil(yb[1]/4)],bounds),X=cap(times(plus(minus(minus(scale(a,2),b),c),C),inv),bounds);
  if(!ok(X)||!ok(Y)||!over(plus(square(X),square(Y)),a))continue;
  const q=[X,Y];
  const other=[1,3,4,6].map(t=>dist(q,p[t]));
  if(!other.every(l=>v.some(h=>over(l,h))))continue;
  if(fresh>=0&&i!==fresh&&j!==fresh&&k!==fresh&&!other.some(l=>over(l,v[fresh])))continue;
  found.push(q);if(j!==k)found.push([X,scale(Y,-1)]);
  if(found.length>20)return true;
 }
 if(found.length<need)return false;
 function clique(count,candidates){
  if(count===need)return true;
  for(let i=0;i<=candidates.length-(need-count);i++){
   const q=candidates[i],next=candidates.slice(i+1).filter(t=>{const l=dist(q,t);return v.some(h=>over(l,h));});
   if(clique(count+1,next))return true;
  }
  return false;
 }
 return clique(0,found);
}
function check(word,depth=12,need=4){
 const w=[...word].map(Number);if(Math.max(...w)!==7)throw Error('saturated metric required');
 const leaves=[],counts={nodes:0,rank:0,exterior:0,open:0};
 function walk(a,b,t){
  counts.nodes++;const q=ranks(w,a,b);if(!q){counts.rank++;return;}
  if(!admitsFour(q.p,q.L,()=>true,-1,need)){counts.exterior++;return;}
  if(t===depth){counts.open++;leaves.push([...a,...b]);return;}
  const A=(a[0]+a[1])/2,B=(b[0]+b[1])/2;
  for(const x of [[a[0],A],[A,a[1]]])for(const y of [[b[0],B],[B,b[1]]])walk(x,y,t+1);
 }
 walk([0,S],[0,S],0);return {word,depth,counts,leaves};
}
module.exports={canonical,check,ranks,admitsFour};
if(require.main===module){const data=require('./eleven-seven-diameter-cycle.json'),words=[...new Set(data.words.flatMap(v=>v.words.map(canonical)))].filter(w=>w.includes('7'));
 console.log(JSON.stringify(words.map(w=>check(w,Number(process.argv[2]||12)))));
}
