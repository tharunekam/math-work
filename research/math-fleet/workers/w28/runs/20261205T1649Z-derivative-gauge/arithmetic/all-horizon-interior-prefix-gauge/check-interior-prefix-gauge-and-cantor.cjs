'use strict';
// Node 18+; exact word arithmetic and deterministic Proth certificates for the large primes.
function check(test,why) { if (!test) throw Error(why); }
function originalPrimes(lo,hi) {
  const primes=[];
  for(let p=lo;p<hi;p++){
    let prime=p>=2;
    for(let q=2;q*q<=p&&prime;q++) if(p%q===0)prime=false;
    if(prime)primes.push(p);
  }
  return primes;
}
const smallPrimes=originalPrimes(2,2000);
function power(a,e,m){
  let x=1n; a%=m;
  while(e){if(e&1n)x=x*a%m; e>>=1n; if(e)a=a*a%m;}
  return x;
}
function jacobi(a,n){
  let s=1;a%=n;
  while(a){
    while((a&1n)===0n){a>>=1n;const r=n%8n;if(r===3n||r===5n)s=-s;}
    [a,n]=[n,a];if((a&3n)===3n&&(n&3n)===3n)s=-s;a%=n;
  } return n===1n?s:0;
}
function proth(lo,hi){
  const powerOfTwo=1n<<BigInt(Math.ceil(hi.toString(2).length/2)+1);
  let k=(lo-1n+powerOfTwo-1n)/powerOfTwo;
  if(!(k&1n))k++;
  for(;k*powerOfTwo+1n<hi;k+=2n){
    const p=k*powerOfTwo+1n;
    if(smallPrimes.some(q=>p%BigInt(q)===0n))continue;
    let a=2n;while(a<64n&&jacobi(a,p)!==-1)a++;
    if(a<64n&&power(a,(p-1n)/2n,p)===p-1n){
      // Proth: each prime divisor would be 1 mod 2^e; a composite then exceeds p.
      check(k<powerOfTwo&&(k&1n)===1n&&p>=lo,'Proth factor or bin');
      return {p,a};
    }
  } throw Error('bin exhausted');
}
const P=10000000,n=21,free=6,base=BigInt(P);
const bins=Array.from({length:n},(_,i)=>{
  const lo=P+Math.ceil(i*P/n**3),hi=P+Math.ceil((i+1)*P/n**3);
  const ps=originalPrimes(lo,hi);check(ps.length>=2,'first-stage bin');return ps;
});
const products=[];
for(let w=0;w<2**free;w++){
  let m=1n,f=1n;
  bins.forEach((xs,i)=>{const p=BigInt(xs[i<free&&((w>>i)&1)?xs.length-1:0]);m*=p;f*=p-1n;});
  products.push({m,f});
}
const pmax=BigInt(bins[n-1].at(-1));
let separationChecks=0;
for(let mask=1;mask<1<<free;mask++){
  const r=mask.toString(2).split('1').length-1,den=pmax**BigInt(2*r);
  // All choices outside mask fixed to zero; the rational spacing argument holds at every r.
  const ws=products.filter((_,w)=>(w&~mask)===0);
  for(let i=0;i<ws.length;i++)for(let j=0;j<i;j++){
    const a=ws[i],b=ws[j],v=a.f*b.m-b.f*a.m;
    check(2n*(v<0n?-v:v)*den>=a.m*b.m,'partial-bin rational spacing');separationChecks++;
  }
}
const M=base**BigInt(n),P2=M*339n; // ceil(21 log(10^7))=339
const n2=349; // ceil(log(P2)+4)
check(Math.ceil(n*Math.log(P))===339&&Math.ceil(n*Math.log(P)+Math.log(339)+4)===n2,'scale rounding');
let d=1n,f=1n,certificateChecksum=0n;
for(let i=0;i<n2;i++){
  const div=BigInt(n2)**3n;
  const lo=P2+(BigInt(i)*P2+div-1n)/div,hi=P2+(BigInt(i+1)*P2+div-1n)/div;
  const c=proth(lo,hi); d*=c.p; f*=c.p-1n;
  certificateChecksum=(certificateChecksum*1000003n+c.p+991n*c.a)%((1n<<127n)-1n);
}
const anchor=products[37],xnum=anchor.f*f,xden=anchor.m*d;
const gapNum=anchor.f*(d-f),gapDen=xden;
const Hnum=3n*gapDen,Hden=2n*gapNum;
check(Hnum>anchor.m*Hden&&Hnum<3n*anchor.m*Hden,'H comparable to actual m');
check(Hnum>3n**289n*Hden&&27n**17n>pmax*10n**17n,'smoothness');
check(2n*xnum>xden&&xnum<xden,'Euler point');
check(2n*gapNum*Hnum===3n*gapDen*Hden,'centered interior gap');
// A finite measure with genuine integer weights. Cover all moving windows via mesh neighbours.
const gs=[3,5,7,11,13,17,19,23,29,31,37,41];
const k=3;
function binom(n,k){let x=1n;for(let i=0;i<k;i++)x=x*BigInt(n-i)/BigInt(i+1);return x;}
const words=Array.from({length:2**gs.length},(_,w)=>{
  let m=1n,f=1n,v=1n,count=0;
  gs.forEach((pp,i)=>{const p=BigInt(pp);if(w&(1<<i)){m*=p;f*=p-1n;count++;}else v*=p-1n;});
  return {m,f,v:v*binom(count,k),count};
});
let coverTests=0,positiveHigh=0;
for(const width of [80,160,320]){
  const D=BigInt(width),bins=Array(width+1).fill(0n),low=new Set(),cut=15000000n;
  let highMass=0n;for(const w of words){
    const i=Number(D*w.f/w.m);
    if(w.m<cut){for(const j of [i-1,i,i+1])if(j>=0&&j<=width)low.add(j);}
    else {bins[i]+=w.v;highMass+=w.v;}
  }
  const threshold=highMass/BigInt(width*2),bad=new Set();
  for(let i=0;i<=width;i++){
    const neighbours=(bins[i-1]||0n)+bins[i]+(bins[i+1]||0n);
    if(neighbours>threshold)bad.add(i);
    if(neighbours>threshold&&!low.has(i))positiveHigh++;
    for(const off of [0n,1n,2n]){
      const coord=3n*BigInt(i)+off;
      const hit=words.reduce((acc,z)=>{const gap=3n*D*z.f-coord*z.m;
        return acc+((gap<0n?-gap:gap)<3n*z.m?z.v:0n);},0n);
      if(hit>threshold)check(low.has(i)||bad.has(i),'moving window cover');
      coverTests++;
    }
  }
  check(BigInt(bad.size)*threshold<=3n*highMass,'bounded overlap');
}
const result={firstStageBins:n,leastPrimesInBin:Math.min(...bins.map(x=>x.length)),firstStageWords:products.length,
  simultaneousCoordinateSpacingChecks:separationChecks,secondStageProthPrimes:n2,secondStagePrimeBits:P2.toString(2).length,
  certificateChecksum:String(certificateChecksum),actualPrefix:String(anchor.m),floorHOverM:String(Hnum/(Hden*anchor.m)),
  floorScaledHOverM:String(1000000n*Hnum/(Hden*anchor.m)),coverWords:words.length,coverTests,positiveHigh};
console.log(JSON.stringify(result,null,2));
