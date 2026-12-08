'use strict';
const U=1n<<112n;
const scale=42n,zero=0n;
function mn(...xs){return xs.reduce((a,b)=>a<b?a:b);}
function mx(...xs){return xs.reduce((a,b)=>a>b?a:b);}
function lower(lo,hi){
 let theta=0n,sum=0n;for(let i=0;i<=4;i++){theta=mx(theta,(i===4?U:lo[i])-sum);if(i<4)sum+=hi[i];}
 let best=scale*theta,h=theta,cost=0n;
 for(let j=0;j<4;j++){
  for(let k=j;k<4;k++){
   const a=lo[k],A=hi[k];best=mx(best,scale*(h+mn(a,U-A)));
   for(let l=k+1;l<4;l++){
    const b=lo[l],B=hi[l];
    let rate=scale*(mn(a+b,2n*b-A)+mn(0n,U-2n*B));
    if(2n*B<=U){
      const loss=21n*mx(0n,4n*A-U-b);
      const line=mn(scale*(a+b),scale*b+14n*a,scale*(U-A))-loss;
      const hyper=mn(scale*(a+b),14n*(U-A+2n*b),scale*(2n*U-3n*A-B))-loss;
      rate=mx(rate,line,hyper);
    }
    best=mx(best,scale*h+rate);
   }
  }
  if(j<=2)best=mx(best,scale*((j===2?U:lo[j+2])-cost));
  if(j<=1)best=mx(best,30n*(j===1?U:lo[3])-scale*cost);
  const next=j===3?U:lo[j+1];cost+=mx(0n,2n*hi[j]-next);
  h+=mx(0n,mn(lo[j],next-hi[j]));best=mx(best,scale*h);
 }
 return best;
}
function verify(){
 const eps=U/(1n<<80n),rhs=scale*(3n*U-5n*eps);
 let nodes=0,leaves=0,maxDepth=0,minNumerator=null;
 const histogram={};
 function walk(lo,hi,d){
  for(let i=1;i<4;i++)lo[i]=mx(lo[i],lo[i-1]);for(let i=2;i>=0;i--)hi[i]=mn(hi[i],hi[i+1]);
  if(lo.some((v,k)=>v>hi[k]))return;
  nodes++;maxDepth=Math.max(d,maxDepth);const value=lower(lo,hi);
  if(5n*value>=rhs){leaves++;minNumerator=minNumerator===null?value:mn(value,minNumerator);histogram[d]=(histogram[d]||0)+1;return;}
  let k=0;for(let i=1;i<4;i++)if(hi[i]-lo[i]>hi[k]-lo[k])k=i;
  const mid=(lo[k]+hi[k])/2n;if(mid<=lo[k]||mid>=hi[k])throw Error('unresolved box');
  const left=hi.slice(),right=lo.slice();left[k]=mid;right[k]=mid;walk(lo.slice(),left,d+1);walk(right,hi.slice(),d+1);
 }
 walk([0n,0n,0n,0n],[U,U,U,U],0);
 return {binaryPrecision:112,comparisonSlack:'2^-80',nodes,leaves,maxDepth,
  gridScale:String(scale*U),minimumProvedNumerator:String(minNumerator),leafDepthHistogram:histogram};
}
module.exports={lower,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
