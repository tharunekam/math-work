"use strict";
const sum=a=>a.reduce((x,y)=>x+y,0n),sq=x=>x*x,abs=x=>x<0n?-x:x;
const add=(x,y)=>x+y;
function convol(a,b){const n=a.length,c=Array(n).fill(0n);for(let i=0;i<n;i++)for(let j=0;j<n;j++)c[(i+j)%n]+=a[i]*b[j];return c;}
function correlate(a,b){return convol(a,b.map((_,j)=>b[(b.length-j)%b.length]));}
const norm=v=>sum(v.map(sq)),power=(a,k)=>{let b=Array(a.length).fill(0n);b[0]=1n;for(let s=0;s<k;s++)b=convol(a,b);return b};
let samples=0,shift=0,nonzero=0;let witness=null;
function check(m,real){
  const p=m.length,P=BigInt(p),M=sum(m);if(!M)return;
  const a=correlate(m,m),w=correlate(a,a),r=correlate(w,w),H=convol(r,w),C=norm(r);
  if(norm(w)!==norm(power(m,4))||norm(r)!==norm(power(m,8))||norm(H)!==norm(power(m,12)))throw Error("time domain Parseval identities for raw eighth, sixteenth, twenty-fourth moments");
  let mJ=0n;for(let d=0;d<p;d++){
    const dif=w.map((u,i)=>abs(u-w[(i+d)%p]));const J=sum(dif.map((u,i)=>u*(H[i]+H[(i+d)%p])));
    if(sq(J)>4n*norm(dif)*norm(H))throw Error("weighted Fourier transport inequality");
    const direct=sum(w.map((v,x)=>sum(w.map((u,y)=>{
      const dx=w[(x+d)%p],dy=w[(y+d)%p],l=v<=dx?v:dx,k=u<=dy?u:dy;
      return (v*u-l*k)*r[(y-x+p)%p];}))));
    if(direct>2n*J)throw Error("endpoint loss missing a center shift");
    if(J>0n)nonzero++;if(J>mJ)mJ=J;shift++;
  }
  if(real){
    const eighthTail=P*norm(w)-M**8n,base=M**8n;
    const eta=1n<<43n;
    if(eighthTail<=0n||eighthTail*64n*eta**2n>base)throw Error("uncertified empty raw cover");
    if(mJ*eta>C)throw Error("all shifts do not qualify for transport");
    witness={p,actualPhysicalSubset:"all points except (0,0,0)",nonzeroSideLengths:[1,2],rawMarginalAtExceptionalSite:m[0].toString(),rawMarginalElsewhere:m[1].toString(),positiveEighthTailNumerator:eighthTail.toString(),eighthTailDenominator:base.toString(),fullGroupVariationRatioAtMost:"2^-43",eligibleDirectionsIncludingZero:p};
  }samples++;
}
for(const p of [3,5,7,11])for(let s=1;s<=19;s++){
  const m=Array.from({length:p},(_,x)=>BigInt((s*13+x*17+x*x*3+x*s*7)%12));check(m,false);
}
const p=127,m=Array(p).fill(BigInt(p*p));m[0]-=4n;check(m,true);
console.log(JSON.stringify({testedMarginals:samples,exactEnergyWeightedShifts:shift,nonzeroVariationCases:nonzero,certifiedPhysicalExample:witness},null,2));
