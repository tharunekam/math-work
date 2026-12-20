'use strict';

function factorial(n) {
  let f=1n;
  for (let i=2; i<=n; i++) f*=BigInt(i);
  return f;
}
function choose(n,j) {
  return factorial(n)/(factorial(j)*factorial(n-j));
}
function derangedInjections(r,h) {
  let sum=0n;
  for (let i=0; i<=h; i++) {
    const term=choose(h,i)*factorial(r+h-i)/factorial(r);
    sum+=(i%2===0 ? term : -term);
  }
  return sum;
}
// Return the number of components of each of the two allowed sizes.
function attainingParts(k,t) {
  const degree=Math.floor(2*t/k), high=2*t-k*degree, low=k-high;
  if (low%(degree+1)!==0 || high%(degree+2)!==0) return null;
  return [...Array(low/(degree+1)).fill(degree+1),
          ...Array(high/(degree+2)).fill(degree+2)];
}
function independencePolynomial(parts) {
  const p=[1n];
  for (const s of parts) {
    p.push(0n);
    for (let j=p.length-1; j>0; j--) p[j]+=BigInt(s)*p[j-1];
  }
  return p;
}
// This tests positive definiteness of the shifted Jacobi matrix, exactly.
function positiveNodes(k,r) {
  const m=Math.floor((k+1)/2);
  let prev=1n, curr=BigInt(r);
  if (curr<=0n) return false;
  for (let j=1; j<m; j++) {
    const next=BigInt(2*j+r)*curr-BigInt(j*(j+r))*prev;
    if (next<=0n) return false;
    prev=curr; curr=next;
  }
  return true;
}
function value(parts,r) {
  return independencePolynomial(parts).reduce((s,c,j)=>s+c*derangedInjections(r,j),0n);
}
function census(k) {
  const pair=[], req=[];
  for (let i=0; i<k; i++) for (let j=i+1; j<k; j++) pair.push([i,j]);
  const pc=x=>{let n=0;while(x){n++;x&=x-1}return n};
  for (let set=0; set<(1<<k); set++) {
    let mask=0;
    pair.forEach(([i,j],h)=>{ if ((set&(1<<i)) && (set&(1<<j))) mask|=1<<h; });
    req.push([mask,pc(set)]);
  }
  const e=pair.length, D=Array.from({length:10},(_,r)=>
    Array.from({length:k+1},(_,h)=>derangedInjections(r+1,h)));
  const minima=D.map(()=>Array(e+1).fill(null));
  for(let mask=0;mask<2**e;mask++) {
    const t=pc(mask), count=Array(k+1).fill(0);
    for (const [forbidden,h] of req) if (!(mask&forbidden)) count[h]++;
    D.forEach((weights,j)=>{
      const z=weights.reduce((s,n,h)=>s+BigInt(count[h])*n,0n);
      if (minima[j][t]===null||z<minima[j][t]) minima[j][t]=z;
    });
  }
  let tests=0,positive=0;
  for(let t=0;t<=e;t++) {
    const parts=attainingParts(k,t);
    if (parts===null) continue;
    for(let r=1;r<=D.length;r++) {
      const candidate=value(parts,r), min=minima[r-1][t];
      if (min>candidate) throw Error('constructed upper bound');
      if ((candidate-min)*factorial(r+1)>2n**BigInt(k+1)) throw Error('all-r bound');
      if (positiveNodes(k,r)) {
        if (min!==candidate) throw Error('positive half-line comparison');
        positive++;
      }
      tests++;
    }
  }
  return {k,graphs:2**e,tests,positive};
}
function run() {
  const checks=Array.from({length:5},(_,i)=>census(i+2));
  const examples=[[12,9,5],[60,45,12],[45,76,15],[50,100,15],[48,96,12]]
    .map(([k,t,r])=>({k,t,r,parts:attainingParts(k,t),positive:positiveNodes(k,r)}))
    .filter(row=>row.parts!==null)
    .map(row=>({...row,objective:value(row.parts,row.r).toString()}));
  const nodeThresholds=[4,8,16,32,64,128,256,512].map(k=>{
    let r=1;while(!positiveNodes(k,r))r++;
    return {k,first_strictly_positive_half_line_functional:r};
  });
  return {checks,examples,nodeThresholds};
}
if (typeof module!=='undefined' && require.main===module)
  console.log(JSON.stringify(run(),null,2));
