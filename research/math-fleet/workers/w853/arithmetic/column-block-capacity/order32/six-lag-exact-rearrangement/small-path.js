"use strict";
function pathPermanent(n,bands,omitRow=-1,omitCol=-1){if((omitRow<0)!==(omitCol<0))throw Error("omissions");
 if(!Number.isInteger(n)||n<2||n>100||!Array.isArray(bands)||!bands.length||bands.length>7||bands[0]!==0||bands.slice(1).some(x=>!Number.isSafeInteger(x)||x<=0)||![omitRow,omitCol].every(k=>Number.isInteger(k)&&k>=-1&&k<n))throw Error("matrix");const e=[];for(let d=1;d<bands.length;d++)if(bands[d]!==d)e.push([d,BigInt(bands[d]-d)]);
 const radius=e.length?e.at(-1)[0]:0,masks=2**(radius+1),stride=n+2,sq=stride*stride,bk=sq*stride,ones=Array(masks).fill(0);if(masks*masks*bk>=2**52)throw Error("unsafe packed state");
 for(let i=1;i<masks;i++)ones[i]=1+ones[i&(i-1)];const sm=Array.from({length:(n+2)**2},(_,i)=>BigInt(i));
 function add(m,k,x){if(x)m.set(k,(m.get(k)||0n)+x);}let layer=new Map([[0,1n]]);let peak=1;
 for(let i=0;i<n;i++){const mid=new Map(),next=new Map(),left=n-i-1,before=Number(omitRow>=0&&omitRow<i)-Number(omitCol>=0&&omitCol<i),after=Number(omitRow>=0&&omitRow<=i)-Number(omitCol>=0&&omitCol<=i);for(const [k,x] of layer){if(!x)continue;const f=Math.floor(k/bk),R=Math.floor(f/masks),C=f%masks,low=k-f*bk,K=Math.floor(low/sq),S=Math.floor(low/stride)%stride,T=low%stride,J=K+ones[C]-ones[R]+before;
  if(i===omitRow){if(!(R&1))add(mid,k,x);continue;}
  if(R&1){add(mid,k-masks*bk,x);continue;}add(mid,k+sq,-sm[i]*x);add(mid,k+sq+stride,x);if(J>T)add(mid,k,sm[J-T]*x);if(T)add(mid,k-1,sm[T*i]*x);
  for(const [d,w] of e)if(i+d<n&&!(C&(1<<d)))add(mid,k+(1<<d)*bk,w*x);}
  for(const [k,x] of mid){if(!x)continue;const f=Math.floor(k/bk),R=Math.floor(f/masks),C=f%masks,low=k-f*bk,K=Math.floor(low/sq),S=Math.floor(low/stride)%stride,T=low%stride;
   function emit(r,c,h,s,t,v){const rr=r>>>1,cc=c>>>1,j=h+ones[cc]-ones[rr]+after;if(h<s||j<t||h+ones[cc]>left||j+ones[rr]>left)return;add(next,(rr*masks+cc)*bk+(h*stride+s)*stride+t,v);}
   if(i===omitCol){if(!(C&1))emit(R,C,K,S,T,x);continue;}
   if(C&1){emit(R,C^1,K,S,T,x);continue;}emit(R,C,K,S,T,-sm[i]*x);emit(R,C,K,S,T+1,x);if(K>S)emit(R,C,K-1,S,T,sm[K-S]*x);if(S)emit(R,C,K-1,S-1,T,sm[S*i]*x);
   for(const [d,w] of e)if(i+d<n&&!(R&(1<<d)))emit(R|(1<<d),C,K,S,T,w*x);}
  layer=next;peak=Math.max(peak,layer.size);}
 return {value:String(layer.get(0)||0n),peak};}
module.exports={pathPermanent};