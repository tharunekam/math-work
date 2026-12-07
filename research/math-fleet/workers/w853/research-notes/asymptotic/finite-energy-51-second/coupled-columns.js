"use strict";
const W=1024n;
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ceil=(a,b)=>-floor(-a,b);
function num(x){const v=Number(x);if(!Number.isSafeInteger(v)||BigInt(v)!==x)throw Error("coupled coefficient width");return v;}
function iroot(x){if(x<2n)return x;let a=1n<<BigInt((x.toString(2).length+1)>>1);for(;;){const b=(a+x/a)>>1n;if(b>=a)return a;a=b;}}
function ceilRoot(x){const s=iroot(x);return s*s===x?s:s+1n;}
function form(a,D,BLo,BHi,k,cols,independent){
 const n=a.n,last=n-2,g=a.groups.length,A=(D.L-D.center.reduce((s,j,d)=>s+(j-d)**2,0))/2;
 const G=Array.from({length:n},(_,i)=>{const row=Array(n).fill(0);for(const j of cols)row[Math.abs(i-j)]+=a.w[j];return row;});
 const Z=[],V=[],Eps=[];
 function primitive(coeff){const out=Array(n).fill(0);for(let j=last;j>=1;j--)out[j]=out[j+1]+coeff[j];return out;}
 function maxPrimitive(c){const f=primitive(c);const v=D.upper(f)-f.reduce((s,x,d)=>s+x*D.center[d],0);if(!Number.isSafeInteger(v))throw Error("primitive bound width");return v;}
 for(const j of cols){let elo=10000000n,ehi=elo,erc=0n,errC=Array(n).fill(0n),wl=Array(n).fill(0n),wh=Array(n).fill(0n);
  for(let i=0;i<n;i++){const x=Math.abs(i-j),p=BigInt(D.center[x]),b=BigInt(G[i].reduce((s,v,d)=>s+v*D.center[d],0)),l=BigInt(BLo[i][k]),h=BigInt(BHi[i][k]),w=BigInt(a.w[j]),m=BigInt(a.all[i*g+k][0]),M=BigInt(a.all[i*g+k][1]);
   elo-=ceil(M*w*p,b);ehi-=floor(m*w*p,b);
   const ah=w*(M*h+m*l),aw=2n*l*h,gh=w*(M*h-m*l);
   const X=G[i].map((v,d)=>(d===x?b:0n)-p*BigInt(v));
   let left=b*BigInt(D.lo[x])-p*h,right=b*BigInt(D.hi[x])-p*l;
   const xc=X.map(num);
   left=BigInt(Math.max(num(left),D.lower(xc)));right=BigInt(Math.min(num(right),D.upper(xc)));if(left>right)throw Error("numerator interval");
   const slope=left>=0n?1n:right<=0n?-1n:right+left,den=left<0n&&right>0n?right-left:1n,inter=left<0n&&right>0n?-2n*left*right:0n;
   const div=aw*b;
   erc+=ceil(W*gh*inter,div*den);
   for(let d=1;d<n;d++)if(X[d]){const c=-W*ah*X[d];wl[d]+=floor(c,div);wh[d]+=ceil(c,div);errC[d]+=ceil(W*gh*slope*X[d],div*den);}
  }
  const zi=num(floor(elo+ehi,2n)),v=Array(n).fill(0);let maxR=0n;
  for(let d=1;d<=last;d++){const lo=wl[d]-wh[d+1],hi=wh[d]-wl[d+1],b=floor(lo+hi+W,2n*W);v[d]=num(b);const z1=hi-b*W,z2=b*W-lo;if(z1>maxR)maxR=z1;if(z2>maxR)maxR=z2;}
  const m0=Math.max(num(ehi)-zi,zi-num(elo)),er=m0+num(ceil(BigInt(A)*maxR+erc+BigInt(D.upper(errC.map(num))),W));
  if(er<0)throw Error("negative error");const lo=zi-maxPrimitive(v.map(x=>-x))-er,hi=zi+maxPrimitive(v)+er;
  const z=independent[j];z[0]=Math.max(lo,z[0]);z[1]=Math.min(hi,z[1]);if(z[0]>z[1])throw Error("bounds reversed");z[2]=Math.max(Math.abs(z[0]),Math.abs(z[1]));Z.push(zi);V.push(v);Eps.push(er);
 }
 const integral=(x)=>{if(!Number.isSafeInteger(x))throw Error("coupled Gram width");return x;};
 const linear=Array(n).fill(0),gram=Array.from({length:n},()=>Array(n).fill(0));
 for(let h=0;h<cols.length;h++)for(let d=1;d<=last;d++){linear[d]=integral(linear[d]+2*Z[h]*V[h][d]);for(let e=1;e<=last;e++)gram[d][e]=integral(gram[d][e]+V[h][d]*V[h][e]);}
 const row=linear.map((v,d)=>d>0&&d<=last?integral(v+maxPrimitive(gram[d])):0);
 const sq=BigInt(integral(Z.reduce((s,x)=>integral(s+x*x),0)+maxPrimitive(row))),err=Eps.reduce((s,x)=>s+BigInt(x)**2n,0n);
 if(sq<0n)throw Error("quadratic variance");const upper=sq+err+2n*ceilRoot(sq*err);return upper;
}
module.exports={form};