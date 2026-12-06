"use strict";
function gcd(x,y){ x=x<0n?-x:x; while(y){const r=x%y;x=y;y=r;} return x; }
function q(x,y=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);if(y<0n){x=-x;y=-y;} const g=gcd(x,y);return [x/g,y/g];}
function add(a,b){a=q(a);b=q(b);return q(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(...xs){return xs.map(x=>q(x)).reduce((a,b)=>q(a[0]*b[0],a[1]*b[1]),q(1));}
function div(a,b){b=q(b);return mul(a,q(b[1],b[0]));}
function sub(a,b){return add(a,mul(-1,b));}
function le(a,b){return sub(a,b)[0]<=0n;}
function power(a,k){a=q(a);return q(a[0]**BigInt(k),a[1]**BigInt(k));}
function sqrtup(a){a=q(a);const base=1000000000n;let l=0n,h=base;
 while(h*h*a[1]<a[0]*base*base)h*=2n;
 while(h-l>1n){const y=(l+h)/2n;if(y*y*a[1]<a[0]*base*base)l=y;else h=y;}return q(h,base);}

const unit=10n**35n;
function ceilDiv(x,y){return (x+y-1n)/y;}
function convert(x){return ceilDiv(x[0]*unit,x[1]);}
function binom(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-k+j)/BigInt(j);return x;}
// Output[k] bounds the absolute total of Taylor orders >=2 in nonpaired degree k.
function bounds(n,kmax,F,diagonal,sigma,quadraticMixed,minColor=2,mixedSquare=null,perturbOp=null){
 const naturalMoments=[0,2001,311330093,66034637,160149641,73839869,103512651,68424903,76872555,60846158,62122592,53896095,52863656,48112401,46484605,43425376,41789730,39636520,38171996,36553088,35292995,34018497,32947958,31912545,31004213,30144486,29370966,28645820,27983372,27364450,26793557,26260322,25765251,25302275,24870402,24465771,24086944], centeredPowers=[0,311330094,52664325,97307657,46813907,54824621,39914274,40312860,34446277,33305818,30387351,29130678,27399448,26331288,25176148,24323392,23493600,22821762,22197351];
 const root=sqrtup(sigma),inv=sqrtup(q(1,n)),weights=[[],[]],P=[[unit]],D=[[0n]],out=[q(0)],fact=[1n],fall=[q(1)];
 for(let k=1;k<=kmax;k++){fact[k]=BigInt(k)*fact[k-1];fall[k]=mul(fall[k-1],q(n,n-k+1));}
 for(let l=2;l<=kmax;l++){
  weights[l]=[];for(let j=0;j<=l;j++){
   let cap;
   if(j===0){cap=l===2?sigma:q(naturalMoments[l],1000000000);}
   else if(j===1){cap=mul(l===2?root:sqrtup(q(centeredPowers[l-1],1000000000)),F);if(l===2&&quadraticMixed&&le(quadraticMixed,cap))cap=quadraticMixed;}
   else{cap=mul(power(F,2),power(diagonal,j-2));}
   weights[l][j]=convert(mul(binom(l,j),sqrtup(cap),power(inv,l-2)));
  }
 }
 const tracePoly=[],paired=[ [unit] ];const lx=convert(q(501,1000)),ly=convert(F),sx=convert(sigma),sy=convert(power(F,2)),mixed=convert(quadraticMixed||mul(root,F)),four=convert(q(6535,100000));
 const ceilMul=(x,y)=>ceilDiv(x*y,unit),xp=[unit],yp=[unit];for(let j=1;j<=kmax;j++){xp[j]=ceilMul(xp[j-1],lx);yp[j]=ceilMul(yp[j-1],ly);}
 for(let m=2;m<=kmax;m+=2){const h=m/2,x=Array(m+1);x[0]=m===2?sx:ceilMul(four,xp[m-4]);x[m]=ceilMul(sy,yp[m-2]);
  for(let j=1;j<m;j++){
   const a=m-j;let v=ceilMul(ceilMul(mixed,xp[a-1]),yp[j-1]),all=binom(m,j)*v;
   if(mixedSquare){const mu=convert(sqrtup(mixedSquare)),hl=convert(sqrtup(q(501,1000))),yt=perturbOp?convert(perturbOp):ly,prod=(v,b,e)=>{while(e--)v=ceilMul(v,b);return v;};
    if(j===1&&a>=2){const tw=2*a-1,tr=tw===3?sqrtup(mul(sigma,q(6535,100000))):mul(q(6535,100000),power(q(501,1000),tw-4)),upper=ceilMul(mu,convert(sqrtup(tr)));all=binom(m,j)*(upper<v?upper:v);}
    if(j>=2){let sum=0n,num=0n;for(let runs=1;runs<=Math.min(a,j);runs++)for(let repeated=0;repeated<=Math.min(runs,j-runs);repeated++){
     let ways=j===runs?(repeated===0?1n:0n):(repeated>0?binom(runs,repeated)*binom(j-runs-1,repeated-1):0n);if(!ways)continue;
     ways=ways*BigInt(m)*binom(a-1,runs-1)/BigInt(runs);const cut=runs+repeated;if(cut<2)throw Error("two interfaces");const bound=prod(prod(prod(unit,mu,cut),hl,2*a-cut),yt,j-cut);
     sum+=ways*(bound<v?bound:v);num+=ways;
    }if(num!==binom(m,j))throw Error("cyclic interface tally");if(sum<all)all=sum;}
   }x[j]=all;}tracePoly[h]=x;
  const d=Array(m+1).fill(0n);
  for(let e=1;e<=h;e++)for(let j=0;j<=2*e;j++)for(let l=0;l<=m-2*e;l++)d[j+l]+=tracePoly[e][j]*paired[h-e][l];
  paired[h]=d.map(z=>ceilDiv(z,BigInt(m)*unit));
 }
 const cluster=[[unit]];for(let k=1;k<=kmax;k++){cluster[k]=[];for(let j=0;j<=k;j++){let a=0n;for(let l=3;l<=k;l++)for(let b=Math.max(0,j-k+l);b<=Math.min(j,l);b++)a+=weights[l][b]*cluster[k-l][j-b];cluster[k][j]=ceilDiv(a,BigInt(k)*unit);}}
 function rootBound(z,d){if(z===0n)return 0n;const num=z*unit;let low=0n,high=1n<<BigInt(Math.ceil(num.toString(2).length/2));while(high-low>1n){const mid=(low+high)/2n;if(mid*mid*d<num)low=mid;else high=mid;}return high;}
 for(let k=1;k<=kmax;k++){
  P[k]=[];D[k]=[];let total=0n;
  for(let j=0;j<=k;j++){
   let pure=0n,other=0n;
   for(let l=2;l<=k;l++)for(let s=Math.max(0,j-k+l);s<=Math.min(j,l);s++){
    const z=weights[l][s],a=P[k-l][j-s],b=D[k-l][j-s];
    if(l===2){pure+=z*a;other+=z*b;}else{other+=z*(a+b);}
   }
   P[k][j]=ceilDiv(pure,BigInt(k)*unit);if(k%2===0){const th=rootBound(paired[k/2][j],fact[k-j]*fact[j]);if(th<P[k][j])P[k][j]=th;}D[k][j]=ceilDiv(other,BigInt(k)*unit);let cl=0n;for(let h=0;2*h+3<=k;h++)for(let b=Math.max(0,j-k+2*h);b<=Math.min(j,2*h);b++)cl+=P[2*h][b]*cluster[k-2*h][j-b];const grouped=ceilDiv(cl,unit);if(grouped<D[k][j])D[k][j]=grouped;
   if(j>=minColor){const p=P[k][j],d=D[k][j];total+=fact[k-j]*fact[j]*(2n*p*d+d*d);}
  }
  out[k]=mul(fall[k],q(total,unit*unit));
 }
 return out;
}
module.exports={bounds};