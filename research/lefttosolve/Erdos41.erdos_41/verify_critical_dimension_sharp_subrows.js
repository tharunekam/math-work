"use strict";
// Node 18+. Check the two absolute-scale counts and the finite lattice analogue
// of smoothing a signed sum, retaining exact integer numerators throughout.
function demand(p, m) { if (!p) throw new Error(m); }
function scaleCounts() {
  // Q=4096=2^12 makes mid-shell widening 3 sqrt(R) exact at all levels.
  // Since endpoints are integers, intersect logarithmic test annuli indexed
  // by l, including t=0 separately. Use BigInt to avoid huge-scale rounding.
  const q = 4096n, pow = Array.from({length: 61}, (_,i)=>q**BigInt(i));
  let cases=0, small=0, good=0, annuli=0, atZero=0;
  for(let d=0; d<=50; ++d){
    const counts=Array(61).fill(0);
    let smallBases=0,zeroBases=0;
    for(let j=d; j<=60; ++j){
      const R=pow[j], a=pow[j-d], root=64n**BigInt(j);
      const large=a>=3n*root;
      if(!large){ ++smallBases; demand(j<=2*d,"widened source scale"); }
      const lower=2n*a-3n*root, upper=12n*R+3n*root;
      if(lower<=0n)++zeroBases;
      if(large) demand(lower>=a && upper<=15n*R,"support comparison");
      for(let l=0;l<=60;++l){
        const low=pow[l], high=q*low;
        if(large && lower<high && upper>=low)++counts[l];
      }
      for(let e=0;e<=d;++e){++cases; if(large)++good; else ++small;}
    }
    demand(smallBases<=d+1 && zeroBases<=smallBases,"origin and small bases");
    atZero+=zeroBases;
    for(const count of counts){++annuli; demand(count<=d+2,"fixed-annulus scale count");}
  }
  return {scaleTriples:cases,largeMinimum:good,smallMinimum:small,testAnnuli:annuli,zeroCompatibleBases:atZero};
}
function mass(entries){return entries.reduce((sum,[,m])=>sum+m,0);}
function conv(A,B,sign=1){
  const out=new Map();
  for(const [x,u] of A)for(const [y,v] of B){
    const key=x+sign*y;out.set(key,(out.get(key)||0)+u*v);
  }
  return [...out.entries()].sort((x,y)=>x[0]-y[0]);
}
function scaleSign(A,s){return A.map(([x,m])=>[x*s,m]);}
function close(A,B){return JSON.stringify(A)===JSON.stringify(B);}
function peak(A){return Math.max(...A.map(([,m])=>m));}
function convolveChecks(){
  const D=[[[3,2],[7,5],[11,3]],[[23,7],[25,1],[33,2]],[[49,4],[51,2],[78,5]]];
  let signedTests=0,points=0,peakTests=0;
  for(let k=0;k<10;++k){
    const shells=D.map((row,i)=>row.map(([x,m])=>[x+i*k,m]));
    const kernels=[1+k%3,2+(k+1)%4,1+(k+2)%5].map(w=>Array.from({length:w},(_,i)=>[i,1]));
    const sigma=shells.map((A,i)=>conv(A,kernels[i]));
    for(const cs of [[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1],[-1,-1,1],[-1,1,-1],[1,-1,-1],[-1,-1,-1],[2,-3,5],[2,2,-4],[5,-7,1]]){
      const base=shells.map((A,i)=>scaleSign(A,cs[i])).reduce((a,b)=>conv(a,b));
      const dust=kernels.map((A,i)=>scaleSign(A,cs[i])).reduce((a,b)=>conv(a,b));
      const lhs=sigma.map((A,i)=>scaleSign(A,cs[i])).reduce((a,b)=>conv(a,b));
      const rhs=conv(base,dust);
      demand(close(lhs,rhs),"convolution under signed dilation");
      demand(peak(lhs)<=mass(dust)*peak(base),"normalized sup contraction");
      points+=lhs.length; ++signedTests;
    }
    for(let i=0;i<3;++i){
      const K=kernels[i].length;
      for(const [n,m] of sigma[i]){
        const local=shells[i].filter(([v])=>v>=n-K+1&&v<=n);
        demand(m===mass(local),"local interval peak identity");++peakTests;
      }
    }
  }
  return {signedConvolutions:signedTests,integerOutputBins:points,localPeakChecks:peakTests};
}
function exponents(){
  let orders=0;
  for(let h=2;h<=10000;++h){
    // h/(2h-1)-1/2=1/(4h-2), exactly with integers.
    demand(2*h-(2*h-1)===1,"strict counting threshold");
    demand(2*(2*h-1)===4*h-2,"counting gap");++orders;
  }
  return {orderThresholds:orders};
}
function run(){return {...scaleCounts(),...convolveChecks(),...exponents()};}
console.log(JSON.stringify(run(),null,2));
