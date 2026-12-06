"use strict";
function approximate(n){
 let a=new Float64Array(n).fill(2);
 for(let t=0;t<72;t++){
  let tot=0,w=0;for(let i=0;i<n;i++){tot+=a[i];w+=i*a[i];}
  const b=new Float64Array(n);let left=0;
  for(let i=0;i<n;i++){b[i]=Math.sqrt(n*n*a[i]/w);left+=a[i];w+=2*left-tot;}
  a=b;
 }
 return Array.from(a,(v,i)=>BigInt(Math.round(5e8*(v+a[n-1-i]))));
}

function verify(low,high){
  const S=1000000000n, unit=1000000000n, F=1000001n,D=1000000n;
  let diagonalSpread=0n, rowSpread=0n, maxSquared=0n,minSquared=2n*unit,worstDiagonal,worstRow;
  for(let n=low;n<=high;n++){
    const a=approximate(n), N=BigInt(n), denom=S**4n*N**3n, pp=[0n],ps=[0n],pt=[0n];
    for(let k=0;k<n;k++){const u=a[k]**2n, b=BigInt(k);pp.push(pp[k]+u);ps.push(ps[k]+u*b);pt.push(pt[k]+u*b*b);}
    const mi=Array(n).fill(2n*unit),ma=Array(n).fill(0n);
    let lowDiag=2n*unit,highDiag=0n;
    // Round lower and upper products outwards in integer units of 10^-9.
    const scaleLo=unit*D**4n, scaleHi=unit*F**4n, denLo=denom*F**4n,denHi=denom*D**4n;
    for(let i=0;i<n;i++){
      const x=BigInt(i);
      for(let j=i;j<n;j++){
        const y=BigInt(j), d1=x+y,d2=x*y;
        const total=pt[n]-d1*ps[n]+d2*pp[n];
        const interior=(pt[j]-pt[i])-d1*(ps[j]-ps[i])+d2*(pp[j]-pp[i]);
        const numerator=a[i]*a[j]*(total-2n*interior);
        const lo=numerator*scaleLo/denLo,hi=(numerator*scaleHi+denHi-1n)/denHi;
        if(lo<mi[i])mi[i]=lo;if(lo<mi[j])mi[j]=lo;
        if(hi>ma[i])ma[i]=hi;if(hi>ma[j])ma[j]=hi;
        if(i===j){if(lo<lowDiag)lowDiag=lo;if(hi>highDiag)highDiag=hi;}
      }
    }
    if(highDiag>maxSquared)maxSquared=highDiag;if(lowDiag<minSquared)minSquared=lowDiag;
    if(highDiag-lowDiag>diagonalSpread){diagonalSpread=highDiag-lowDiag;worstDiagonal=n;}
    for(let i=0;i<n;i++){if(ma[i]-mi[i]>rowSpread){rowSpread=ma[i]-mi[i];worstRow=[n,i];}}
  }
  return {minimumOrder:low,maximumOrder:high,fixedPointScale:String(unit),naturalSquaredNormMinimum:String(minSquared),naturalSquaredNormMaximum:String(maxSquared),diagonalRange:String(diagonalSpread),individualRowRange:String(rowSpread),worstDiagonal,worstRow};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(Number(process.argv[2]),Number(process.argv[3])),null,2));
