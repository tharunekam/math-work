"use strict";
function check(ok, message) { if (!ok) throw Error(message); }
const mod=(a,p)=>(a%p+p)%p;
function inv(a,p) {
  let [u,v,s,t]=[p,0,mod(a,p),1];
  while(s){const q=Math.floor(u/s);[u,s]=[s,u-q*s];[v,t]=[t,v-q*t];}
  check(u===1,'nonunit');return mod(v,p);
}
function nextRng(seed) {
  let x=seed>>>0;
  return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return (x>>>0)/4294967296;};
}
function genericMasks(p,h) {
  const corners=Array.from({length:8},(_,v)=>h.reduce((s,step,i)=>s+(((v>>i)&1)?step:0),0));
  const good=[];
  for(let mask=0;mask<256;mask++) {
    const sums=[0,0,0];
    corners.forEach((n,v)=>{const s=(mask>>v)&1?1:-1;sums[0]+=s;sums[1]+=s*n;sums[2]+=s*(n*n%p);});
    if(sums.every(n=>n%p===0)) good.push(mask);
  }
  return {corners,good};
}
function realExample(N,p,h,freq) {
  const {corners,good}=genericMasks(p,h);
  check(JSON.stringify(good)==='[105,150]' && new Set(corners).size===8,'unexpected extra Fourier characters');
  const parity=[-1,1,1,-1,1,-1,-1,1],k=inv(24,N),rng=nextRng(N);
  const Q=Array.from({length:3},()=>Math.floor(rng()*p));
  const phaseIndex=Array.from({length:Math.floor((p-1)/N)+1},(_,j)=>{
    const j2=mod(j*j,N);return mod(k*mod(j2*j2,N),N);
  });
  const QT=n=>mod(Q[0]+mod(Q[1]*n,p)+mod(Q[2]*(n*n%p),p),p);
  const bits=new Uint8Array(p);
  let count=0;
  for(let n=0;n<p;n++) {
    const phase=QT(n)/p+phaseIndex[Math.floor(n/N)]/N;
    bits[n]=rng()<(1+Math.cos(2*Math.PI*phase))/2?1:0;
    count+=bits[n];
  }
  const density=count/p,phaseRoots=Array.from({length:N},(_,j)=>[Math.cos(2*Math.PI*j/N),Math.sin(2*Math.PI*j/N)]);
  let rp=0,ip=0,rm=0,im=0,ra=0,ia=0;
  for(let n=0;n<p;n++) {
    let signed=0,prod=1;
    for(let v=0;v<8;v++) {
      const point=(n+corners[v])%p;
      signed+=parity[v]*phaseIndex[Math.floor(point/N)];
      prod*=bits[point]-density;
    }
    const [a,b]=phaseRoots[mod(signed,N)], angle=-2*Math.PI*mod(freq*n,p)/p;
    const co=Math.cos(angle),si=Math.sin(angle);
    rp+=a*co-b*si;ip+=a*si+b*co;
    rm+=a*co+b*si;im+=a*si-b*co;
    ra+=prod*co;ia+=prod*si;
  }
  const norm=(a,b)=>Math.hypot(a,b)/p;
  const plus=norm(rp,ip),minus=norm(rm,im);
  const ensemble=norm(rp+rm,ip+im)/65536,actual=norm(ra,ia);
  check(plus-minus>1/20 && ensemble>1/1310720,'ensemble signal');
  check(count*3>p && count*3<2*p,'nontrivial density');
  return {N,p,shifts:h,frequency:freq,genericParityMasks:good,
    positiveAmplitudeMicrounits:Math.round(1e6*plus),
    oppositeAmplitudeMicrounits:Math.round(1e6*minus),
    exactEnsembleSignalNanounits:Math.round(1e9*ensemble),
    empiricalBalancedIndicatorSignalNanounits:Math.round(1e9*actual),
    indicatorCardinality:count};
}
let patterns=0;
for(let mask=0;mask<256;mask++) {
  const moments=Array(7).fill(0);
  for(let v=0;v<8;v++) {
    const a=v&1,b=(v>>1)&1,c=(v>>2)&1,sgn=(mask>>v)&1?1:-1;
    [1,a,b,c,a*b,a*c,b*c].forEach((x,i)=>{moments[i]+=sgn*x;});
  }
  if(moments.every(x=>x===0)) {check(mask===105 || mask===150,'nongeneric symbolic pattern');patterns++;}
}
check(patterns===2,'expected two cube parities');
const receipt={symbolicallyClassifiedPatterns:256,universalParityPatterns:patterns,
  models:[realExample(521,271451,[524,522,523],1),
    realExample(1009,1018091,[1015,1010,2021],2)],allChecksPassed:true};
if(typeof module!=='undefined') console.log(JSON.stringify(receipt,null,2));
