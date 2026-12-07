// Node 18+. Deterministic branching and Fourier identities in the endpoint proof.
// The almost-sure estimate uses the stated concentration argument in the manuscript.
"use strict";
function insist(b,s){if(!b)throw Error(s);}
function widthCount(n){return Math.floor(17*Math.log2(1+n/100));}
function schedule(){
  let wide=0, previous=0;
  for(let n=1;n<=200000;++n){
    const b=widthCount(n), delta=b-previous;
    insist(delta===0||delta===1,"narrow/wide schedule");
    insist(b<=17*Math.log2(1+n/100)&&b+1>17*Math.log2(1+n/100),"growth");
    wide+=delta;previous=b;
  }
  return {levelsChecked:200000,wideLevels:wide,ordinaryChildren:256,wideChildren:512};
}
function fourierFactor(){
  const Q=16; // smaller independent replay of the exact same subinterval identity
  const residues=[1,0,3,2];const P=residues.length;
  const parents=[0,3,8,15];
  const add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
  const scale=(x,d)=>x.map(u=>u*d);
  const mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]];
  const e=x=>[Math.cos(-2*Math.PI*x),Math.sin(-2*Math.PI*x)];
  const h=x=>{
    if(!x)return [1,0];const a=2*Math.PI*x;
    return [Math.sin(a)/a,(Math.cos(a)-1)/a];
  };
  const avg=zs=>scale(zs.reduce(add,[0,0]),1/zs.length);
  let maxError=0,checked=0;
  for(let m=-515;m<=515;++m){
    const C=parents.map((u,i)=>Array.from({length:4},(_,j)=>residues[i]+4*j));
    const children=parents.flatMap((u,i)=>C[i].map(v=>Q*u+v));
    const fine=mul(h(m/(Q*Q)),avg(children.map(v=>e(m*v/(Q*Q)))));
    const coarse=mul(h(m/Q),avg(parents.map(u=>e(m*u/Q))));
    const full=avg(Array.from({length:Q},(_,v)=>e(m*v/(Q*Q))));
    const z=avg(parents.map((u,i)=>mul(e(m*u/Q),sub(avg(C[i].map(v=>e(m*v/(Q*Q)))),full))));
    const error=Math.hypot(...sub(sub(fine,coarse),mul(h(m/(Q*Q)),z)));
    maxError=Math.max(maxError,error);insist(error<1e-11,"subinterval identity");++checked;
  }
  return {frequencies:checked,largestAbsoluteError:Number(maxError.toPrecision(3))};
}
function tails(){
  let sum=0;for(let d=0;d<10000;++d)sum+=(d+1)*(d+2)/(1+d)**8;
  // Closed majorant on the omitted tail follows by integral comparison.
  const tailCap=2/(5*9999**5);
  return {finiteScaleWeight:Number(sum.toFixed(12)),omittedTailBound:tailCap};
}
function run(){return {branching:schedule(),fourierIdentity:fourierFactor(),endpointAccounting:tails()};}
console.log(JSON.stringify(run(),null,2));