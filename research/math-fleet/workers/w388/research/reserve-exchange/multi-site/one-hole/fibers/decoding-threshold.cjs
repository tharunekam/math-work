"use strict";
function unitMask(primes) {
  const period=primes.reduce((a,b)=>a*b,1);
  const unit=new Uint8Array(period);unit.fill(1);
  for (const p of primes) for(let j=0;j<period;j+=p)unit[j]=0;
  return unit;
}
function maximalRankSpan(primes,rank) {
  const units=unitMask(primes), P=units.length, a=[];
  for(let j=0;j<P;j++)if(units[j])a.push(j);
  let gap=0;
  for(let j=0;j<a.length;j++){
    const i=j+rank;
    gap=Math.max(gap, a[i%a.length]+P*Math.floor(i/a.length)-a[j]);
  }
  return gap;
}
function maxRun(primes) {
  const units=unitMask(primes),P=units.length;let first=-1,prev=0,gap=0;
  for(let i=0;i<P;i++)if(units[i]){if(first<0)first=i;else gap=Math.max(gap,i-prev);prev=i;}
  return Math.max(gap,P+first-prev)-1;
}
function direct(units,primes,H,required=1) {
  const P=units.length,counts=primes.map(p=>new Int32Array(p));
  let represented=0,bad=0;const needed=primes.reduce((s,p)=>s+p-1,0);
  function adjust(n,by){if(!units[n%P])return;for(let i=0;i<primes.length;i++){
    const v=counts[i],r=n%primes[i]; const before=v[r]>=required;v[r]+=by;represented+=Number(v[r]>=required)-Number(before);
  }}
  for(let j=0;j<H;j++)adjust(j,1);
  for(let i=0;i<P;i++){if(represented!==needed)bad++;adjust(i,-1);adjust(i+H,1);}
  return bad;
}
function distinctWords(units,H){
  const P=units.length,mask=(1n<<BigInt(H))-1n;let w=0n;const seen=new Set();
  for(let j=0;j<H;j++)w=(w<<1n)|BigInt(units[j%P]);
  for(let i=0;i<P;i++){seen.add(w);w=((w<<1n)|BigInt(units[(i+H)%P]))&mask;}
  return seen.size;
}
const primes=[],rows=[];
for(const q of [2,3,5,7,11,13,17,19]){
  primes.push(q);
  const omit=primes.map(p=>({p,Y:maxRun(primes.filter(x=>x!==p))}));
  const R=Math.max(...omit.map(v=>v.p*(v.Y+1)));
  const units=unitMask(primes),period=units.length;
  const before=direct(units,primes,R-1),at=direct(units,primes,R);
  if(!before||at)throw Error("threshold mismatch");
  let wordRecovery=null;
  if(q<=13){let lo=0,hi=R;while(hi>lo+1){const m=Math.floor((lo+hi)/2);
    if(distinctWords(units,m)<period)lo=m;else hi=m;}
    wordRecovery=hi;
  }
  const noise=[];
  if(q<=13)for(const s of [1,2,4,8]){const threshold=Math.max(...primes.map(p=>p*maximalRankSpan(primes.filter(x=>x!==p),s+1)));
    const badAtPrevious=direct(units,primes,threshold-1,s+1), badAtThreshold=direct(units,primes,threshold,s+1);
    if(!badAtPrevious||badAtThreshold)throw Error("corruption threshold mismatch");
    noise.push({flips:s,threshold,badAtPrevious,badAtThreshold});}
  rows.push({cutoff:q,period,noise,Y:maxRun(primes),threshold:R,badAtPrevious:before,badAtThreshold:at,
    trueCyclicWordInjectivityThreshold:wordRecovery,omittedPrimeGaps:omit});
}
console.log(JSON.stringify({rows},null,2));