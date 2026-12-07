'use strict';
function reflectedBoxes(c,L,graph,delta,initial) {
 const n=c.length,N=BigInt(n),Q=10n**12n,den=N*N*Q*Q,U=10n**9n;
 const floor=(a,b)=>a/b-(a%b<0n?1n:0n),ceil=(a,b)=>-floor(-a,b);
 const max=(x,y)=>x>y?x:y;
 if(n!==49||c.some(v=>v<=0n||v>=3n*Q)||!Number.isSafeInteger(delta)||delta<0||delta>10000000)throw Error('scale proof input');
 function sqrtUp(x){let a=0n,b=1n;while(b*b<x)b*=2n;while(b-a>1n){const m=(a+b)/2n;if(m*m>=x)b=m;else a=m;}return x===0n?0n:b;}
 const D=BigInt(delta),x=sqrtUp(U*D),B=c.map((v,i)=>c.map((w,j)=>v*w*BigInt(Math.abs(i-j))));
 function rowSum(i,d,fn){let v=0n;for(const j of [i-d,i+d])if(0<=j&&j<n)v+=fn(j);return v;}
 const costs=[];for(let i=0;i<25;i++)for(const sign of [-1n,1n])costs.push((d,j)=>ceil(rowSum(i,d,k=>sign*c[i]*c[k]*BigInt(j-d))*U,den));
 for(const sign of [-1n,1n])costs.push((d,j)=>{let s=0n;for(let i=0;i+d<n;i++)s+=2n*c[i]*c[i+d]*BigInt(j-d);return ceil(sign*s*U,den);});
 const out=graph.maximize(n,L,costs).best,radii=Array.from({length:25},(_,i)=>max(out[2*i],out[2*i+1])+10n),rnorm=sqrtUp(radii.reduce((s,v,i)=>s+(i===24?1n:2n)*v*v,0n)),rmax=U+radii.reduce(max,0n),total=max(out.at(-1),out.at(-2))+10n;
 const beta=ceil(total+2n*ceil(rnorm*x,U)+ceil(rmax*D,U),2n*N);
 let box=initial;
 for(let pass=0;pass<2;pass++){
 const edges=[],diagonals=[],lamps=[0n,100n,200n,400n,600n,900n,1300n,2000n];
 for(let i=0;i<25;i++)for(const sign of [-1n,1n])for(const lamp of lamps){
 function price(j,step){const ix=Math.min(j,n-1-j),lo=(BigInt(box[ix][0])-1000000n)*1000n,hi=(BigInt(box[ix][1])-1000000n)*1000n;
 const v=c[i]*c[j]*BigInt(step),t=B[i][j]+B[i][n-1-j]+2n*v-2n*den/N;
 const a=floor(sign*t*U,2n*den),b=ceil(sign*t*U,2n*den);
 function sup(h){const at=y=>ceil(1000n*h*y-lamp*y*y,1000n*U);let z=max(at(lo),at(hi));if(lamp>0n&&2n*lamp*lo<=1000n*h&&1000n*h<=2n*lamp*hi)z=max(z,ceil(1000n*h*h,4n*lamp*U));return z;}
 return ceil(sign*v*U,den)+max(sup(a),sup(b));}
 diagonals.push(price(i,0));edges.push((d,j)=>rowSum(i,d,k=>price(k,j-d)));
 }
 const opt=graph.maximize(n,L,edges).best;let at=0;const next=[];
 for(let i=0;i<25;i++){const h=[];for(const sign of [-1n,1n]){let least=null;for(const l of lamps){const v=opt[at]+diagonals[at]+ceil(l*D,1000n)+beta+50n;if(least===null||v<least)least=v;at++;}h.push(least);}
 if(U-h[0]<=0n)throw Error('reciprocal lower');const lo=Number(U*1000000n/(U+h[1])),hi=Number(ceil(U*1000000n,U-h[0]));next.push([Math.max(box[i][0],lo),Math.min(box[i][1],hi)]);if(next[i][0]>next[i][1])throw Error('empty coordinate');}
 box=next;
 }
 return box;
}module.exports={reflectedBoxes};