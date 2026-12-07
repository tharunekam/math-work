"use strict";
// Exact BigInt gap and reachability checks, followed by an independent numerical integration diagnostic.
function ok(v){if(!v)throw Error("check failed")}
let rationalGapChecks=0,cycleTransitions=0;
const depths=[0,1,2,4,8,16,32,64,128,256];
for(const B of depths){
 const m=BigInt(B+2),den=16n;
 for(let ti=32n;ti<=(m*m+20n)*den;ti+=7n){
   const deep=ti>=m*den;
   const num=m*m*(ti-den)**2n-(m*m-1n)*(deep?ti*ti-m*m*den*den:0n);
   const exact=deep?(ti-m*m*den)**2n:m*m*(ti-den)**2n;
   ok(num===exact&&num>=0n);rationalGapChecks++;
 }
 const D=BigInt(2+Math.ceil(Math.log2(B+4))),width=1n,stride=D-1n;
 const N0=(m*(D+width)-2n*D+stride-1n)/stride,N=N0>1n?N0:1n;
 for(let i=0n;i<N;i++){
   ok(D+(i+1n)*stride+width<=2n*D+i*stride);cycleTransitions++;
 }
 ok(m*(D+width)<=2n*D+N*stride);cycleTransitions++;
}
function logCore(h){if(h<=16)return h;let v=16;const k=Math.floor(h);for(let i=16;i<k;i++)v+=Math.log((i+1)/4);return v+(h-k)*Math.log((k+1)/4)}
let numericRows=0,maxOrdinary=0,maxInflated=0;
for(const B of [0,1,4,16,32]){
 const a=1/(B+2),H=Math.ceil(B)+20,j=Math.ceil(H*Math.log((H+1)/4)),logH=logCore(H);
 const logf=h=>h<=H?logCore(h):logH+j*Math.log(h/H);
 const logExtra=Math.log(1-Math.E/3)+Math.log(B+2)+logf(B+1)-Math.log(4*Math.E);
 const points=[1,1.125,1.25,1.5,2,4,15,15.5,16,16.5,B+1,B+1.5,H-1,H-.5,H,H+.5,2*H,(H+1)/a,4*(H+1)/a];
 for(const h of points){
  const t=h+1,lf=logf(h);
  function integral(y,logMult){if(y<=1)return 0;const cuts=[1,...Array.from({length:H-15},(_,i)=>16+i).filter(x=>x>1&&x<y),y];let s=0;
   for(let k=1;k<cuts.length;k++){const l=cuts[k-1],r=cuts[k];
    if(l>=H){const lr=logf(r)+logMult-lf;const difference=-Math.expm1((j+1)*Math.log(l/r));s+=r*Math.exp(lr)*difference/(j+1)}
    else{const slope=(logf(r)-logf(l))/(r-l);s+=Math.exp(logf(r)+logMult-lf)*(-Math.expm1(-slope*(r-l)))/slope}
   }return s/t;
  }
  const ord=integral(t,0),full=ord+integral(a*t,logExtra);
  ok(ord<=Math.E/3+1e-11&&full<=1-(1-Math.E/3)/2+1e-11);
  maxOrdinary=Math.max(ord,maxOrdinary);maxInflated=Math.max(full,maxInflated);numericRows++;
 }
}
console.log(JSON.stringify({rationalGapChecks,cycleTransitions,numericRows,maxOrdinary:Number(maxOrdinary.toFixed(10)),maxInflated:Number(maxInflated.toFixed(10)),result:"pass"}));
