'use strict';
function projectFromRootBays(word,T){
 const D=BigInt(T.den),Z=[0n,0n],U=[D,D],K=T.inputs.length+1,domain=10000000000n,n=7;
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,fl=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ceil=(a,b)=>-fl(-a,b),plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]],half=a=>[fl(a[0],2n),ceil(a[1],2n)];
 function mul(a,b){const q=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(q.reduce(min),D),ceil(q.reduce(max),D)];}
 function sq(a){const u=a[0]*a[0],v=a[1]*a[1];return [a[0]<=0n&&a[1]>=0n?0n:fl(min(u,v),D),ceil(max(u,v),D)];}
 function divide(a,b){if(b[0]<=0n)throw Error('nonpositive pivot');const q=[a[0],a[1]].flatMap(x=>[b[0],b[1]].map(y=>[fl(x*D,y),ceil(x*D,y)]));return [q.map(x=>x[0]).reduce(min),q.map(x=>x[1]).reduce(max)];}
 function sqrtFloor(q){if(q<=0n)return 0n;let a=1n<<BigInt(Math.ceil(q.toString(2).length/2));for(;;){const z=(a+q/a)>>1n;if(z>=a)return a;a=z;}}
 const rt=a=>[sqrtFloor(max(0n,a[0])*D),sqrtFloor(max(0n,a[1])*D)+1n],disjoint=(a,b)=>a[0]>b[1]||b[0]>a[1];
 const W=Array.from({length:n},()=>Array(n).fill(-1));let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)W[i][j]=W[j][i]=+word[k++];
 const bays=T.cells.filter(c=>c.isBay),boxes=[],reasons={negative:0,edge:0,box:0};
 function test(ids){
  const v=[U,...ids.map(j=>[BigInt(bays[j].lo),BigInt(bays[j].hi)])],dist=(i,j)=>i===j?Z:v[W[i][j]];
  const X=Array.from({length:n},(_,i)=>half(minus(plus(U,dist(0,i)),dist(1,i)))),h=X.map((x,i)=>minus(dist(0,i),sq(x)));if(h.some(z=>z[1]<0n)){reasons.negative++;return;}
  const pivot=h.reduce((q,z,i)=>z[0]>h[q][0]?i:q,0);let Y;
  if(h[pivot][0]>0n){const height=rt(h[pivot]);Y=X.map((x,i)=>divide(minus(half(minus(plus(dist(0,i),dist(0,pivot)),dist(i,pivot))),mul(x,X[pivot])),height));}
  else Y=h.map(z=>{const t=rt(z)[1];return [-t,t];});
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(disjoint(plus(sq(minus(X[i],X[j])),sq(minus(Y[i],Y[j]))),dist(i,j))){reasons.edge++;return;}
  const xy=X.map((x,i)=>[x,Y[i]].map(z=>{const center=fl((z[0]+z[1])*domain+D,2n*D);
    if((center-3n)*D>z[0]*domain||z[1]*domain>(center+3n)*D)throw Error('inexact observer lift');
    return String(center);}));
  reasons.box++;boxes.push({bayIds:ids.slice(),pivot:h[pivot][0]>0n?pivot:-1,xy});
 }
 function run(ids){if(ids.length+1===K){test(ids);return;}for(let j=0;j<bays.length;j++)if(!ids.includes(j)&&bays[j].exclusions[ids.length]===0)run([...ids,j]);}
 run([]);return {reasons,boxes};
}
module.exports=projectFromRootBays;
