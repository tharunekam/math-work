'use strict';

// Reproduce the physical rows of the product-digit example over each entire
// prime field. All combinatorial counts and exponents are exact integers.
// Fourier values are floating-point and carry an independent Parseval check.
function prime(n) {
  if(n<2) return false;
  for(let j=2;j*j<=n;j++) if(n%j===0) return false;
  return true;
}
function check(condition, message) { if (!condition) throw Error(message); }
function field(N) {
  let p=36*N*N+1;
  while(!prime(p)) p++;
  const digits=[], value=new Int32Array(p).fill(-1);
  for(let a=0;a<N;a++) for(let b=0;b<N;b++) {
    const x=a+6*N*b;
    value[x]=b;
    digits.push(x);
  }
  const delta=digits.length/p, phaseRe=[], phaseIm=[];
  for(let t=0;t<p;t++) {
    phaseRe[t]=Math.cos(2*Math.PI*t/p);
    phaseIm[t]=-Math.sin(2*Math.PI*t/p);
  }
  function squaredCoefficient(support,k) {
    let a=0,b=0;
    for(const x of support) { const t=(k*x)%p; a+=phaseRe[t]; b+=phaseIm[t]; }
    return (a*a+b*b)/(p*p);
  }
  const z=Array.from({length:p},(_,k)=>squaredCoefficient(digits,k));
  const exactMass=delta*(1-delta);
  const measuredMass=z.slice(1).reduce((a,b)=>a+b,0);
  const eighth=z.slice(1).reduce((s,x)=>s+x**4,0);
  check(Math.abs(measuredMass-exactMass)<1e-12,'Parseval');
  check(eighth>=delta**8/3-1e-21,'raw eighth moment');
  const peak=Math.max(...z.slice(1));
  check(3*peak**3*exactMass>=delta**8,'true peak');
  let maxAffine=0;
  const interceptCount=new Int32Array(p);
  for(let slope=0;slope<p;slope++){
    interceptCount.fill(0);
    for(const x of digits) {
      const intercept=(value[x]-(slope*x)%p+p)%p;
      maxAffine=Math.max(maxAffine,++interceptCount[intercept]);
    }
  }
  check(maxAffine===N,'rank-two line bound');
  const inv=new Int32Array(p);inv[1]=1;
  for(let c=2;c<p;c++) inv[c]=(p-Math.floor(p/c)*inv[p%c]%p)%p;
  const K=[1,2,3,5,7,11,13];
  const tau=delta*delta/4;
  const dictionary=new Uint8Array(p);
  const individual={};let maxError=0, checks=0;
  for(const k of K){
    const visited=new Uint8Array(p);
    let mass=0,count=0;
    for(let c=1;c<p;c++){
      const h=k*inv[c]%p;
      check(h!==0&&!visited[h],'dilation is not a permutation');
      visited[h]=1; mass+=z[h];
      if(z[h]>=tau){count++;dictionary[c]=1;}
      if([1,2,3,17,p-1,Math.floor(p/2)].includes(c)){
        const row=[];
        for(let t=0;t<p;t++) if(value[(c*t)%p]>=0) row.push(t);
        check(row.length===N*N,'row size');
        const actual=squaredCoefficient(row,k);
        maxError=Math.max(maxError,Math.abs(actual-z[h]));checks++;
      }
    }
    check(Math.abs(mass-exactMass)<2e-12,'fixed-frequency mass');
    individual[k]=count;
  }
  const caught=dictionary.reduce((s,x)=>s+x,0);
  check(tau*caught<=K.length*exactMass,'finite dictionary bound');
  let marks=0, wrong=0;
  for(let i=0;i<p;i++) for(let j=0;j<p;j++){
    const product=i*j%p;
    if(value[product]>=0) marks++;
    if(i*i<N && j*j<N && value[product]!==0) wrong++;
  }
  check(marks===(p-1)*(N*N)+p,'all genuine product rows');
  check(wrong===0 && maxError<1e-12,'local common box or direct Fourier');
  return {N,p,fullTwoDimensionalSites:p*p,markedSites:marks,lineMaximum:maxAffine,
    density:delta,nontrivialEighth:eighth,minimumEighth:delta**8/3,
    largestSquaredAmplitude:peak,perFrequencySquaredMass:measuredMass,
    exactMass,dictionary:K,squaredThreshold:tau,hitsPerFrequency:individual,
    detectedScales:caught,totalNonsingularScales:p-1,directActualFourierChecks:checks,
    maxSquaredCoefficientError:maxError,ordinarySquareSide:Math.ceil(Math.sqrt(N))};
}
const results=[4,8,12,16].map(field);
if(typeof module!=='undefined' && require.main===module)
  console.log(JSON.stringify(results,null,2));
