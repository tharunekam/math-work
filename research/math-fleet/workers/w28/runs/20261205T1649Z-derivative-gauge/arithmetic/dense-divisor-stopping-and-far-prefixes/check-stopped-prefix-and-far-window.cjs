'use strict';
// Finite, exact rational tests of the terminal cylinder and of each coefficient in the insertion identity.
function check(ok,why){if(!ok)throw Error(why);}
const prod=a=>a.reduce((v,b)=>v*BigInt(b),1n);
const bits=m=>m?1+bits(m&(m-1)):0;
function choose(n,k){if(k<0||n<k)return 0n;let v=1n;for(let i=0;i<k;i++)v=v*BigInt(n-i)/BigInt(i+1);return v;}
function table(ps){return Array.from({length:2**ps.length},(_,m)=>{
  let den=1n,num=1n,w=1n;ps.forEach((p,i)=>{if(m&(1<<i)){den*=BigInt(p);num*=BigInt(p-1);}else w*=BigInt(p-1);});
  return {den,num,w,m};
});}
const ps=[2,3,5,7,11,13,17,19,23,29,31,37], whole=table(ps);
function ibits(x){return x.toString(2).length;}
const theta=v=>4n*v*BigInt(1+ibits(v))**4n;
let cylinderTests=0,embeddingTests=0,stoppedBeforeEnd=0,seedTests=0;
for(const npre of [1,3,5]){
  const rest=ps.slice(npre),bs=table(ps.slice(0,npre)),ws=table(rest),total=prod(rest);
  for(const v of bs){seedTests++;
    // Tight integer rules include genuine stops on this short alphabet; the displayed analytic rule
    // is tested too. Both are monotone and stay monotone after bin seeds are embedded via d>=v0.
    for(const rule of [x=>2n*x, x=>3n*x, theta]){
      const count=new Map();
      for(const w of ws){
        let d=1n;
        for(let i=0;i<rest.length;i++)if(w.m&(1<<i)){
          const p=BigInt(rest[i]);if(p>rule(v.den*d)){stoppedBeforeEnd++;break;}d*=p;
        }
        count.set(String(d),(count.get(String(d))||0n)+w.w);
      }
      for(const [key,weight] of count){
        const d=BigInt(key),cut=rule(v.den*d);let num=1n,den=1n,phi=1n;
        const front=1n<<BigInt(ibits(v.den-1n));let aug=front,rel=1n;
        for(const pp of rest){const p=BigInt(pp);if(p<=cut){num*=p-1n;den*=p;}
          if(d%p===0n){phi*=p-1n;check(p<=rule(v.den*rel)&&p<=rule(aug),'augmented prime rule');aug*=p;rel*=p;embeddingTests++;}}
        check(weight*den*phi===total*num,'finite stopped law for seed');cylinderTests++;
      }
    }
  }
}
let insertionTests=0,tiltChecks=0,forcedZeros=0,endpoints=0;
const late=[11,13,17,19,23,29,31,37,41],lt=table(late),inside=15,kk=3;
for(let n=0;n<=6;n++)for(const [lo,hi] of [[7000,8100],[8300,8800],[8900,9300],[9375,9750],[9500,10000],[9600,9880]]) {
  const hit=(num,den)=>BigInt(lo)*den<10000n*num&&10000n*num<BigInt(hi)*den;
  for(let i=0;i<late.length;i++){
    const p=BigInt(late[i]);let lhs=0n,rhs=0n;
    for(const f of lt){const N=bits(f.m&inside);
      if(BigInt(hi)*f.den===10000n*f.num||BigInt(lo)*f.den===10000n*f.num)endpoints++;
      if(f.m&(1<<i)){if(hit(f.num,f.den))lhs+=f.w*choose(n+N,kk);}
      else if(hit(f.num*(p-1n),f.den*p)){
        rhs+=f.w*choose(n+N+(i<4?1:0),kk);
        if(n>=kk&&i<4){check(choose(n+N+1,kk)*BigInt(n+1-kk)<=choose(n+N,kk)*BigInt(n+1),'tilt insertion bound');tiltChecks++;}
      }
    }
    check((p-1n)*lhs===rhs,'Mecke coefficient for exact log Euler factor');insertionTests++;
  }
}
// Verify empty-band probabilities independently by direct forcing vs additive early-label enumeration.
const band=late.slice(0,4),bd=prod(band);
for(let n=0;n<=6;n++)for(const Q of [10,11,15,20,40]){
  let explicit=0n,total=0n,pred=0n,predAll=0n;
  for(let S=0;S<16;S++){
    const r=bits(S),w=choose(n,kk-r);if(!w)continue;
    const free=prod(band.filter((_,i)=>!(S&(1<<i))));
    predAll+=w*free;
    if(!band.some((p,i)=>p<=Q&&(S&(1<<i))))pred+=w*free;else forcedZeros++;
    for(const f of lt){
      const union=S|f.m;total+=w*free*f.w;
      if(!late.some((p,i)=>p<=Q&&(union&(1<<i))))explicit+=w*free*f.w;
    }
  }
  const die=late.filter(p=>p<=Q),vnum=prod(die.map(p=>p-1)),vden=prod(die);
  check(explicit*predAll*vden===total*pred*vnum,'forced empty band');
}
// Independently displace an actual early Euler prefix by one late prime.
const anchorM=3n*5n*7n*11n,anchorF=2n*4n*6n*10n;
const cand=[43,47,53,59,61,67,71],cwords=table(cand);let markedExamples=0;
for(let i=0;i<cand.length;i++)for(const power of [2n,3n,4n]){
  const q=BigInt(cand[i]),H=q**power,e=anchorF*(q-1n),f=anchorM*q;
  // x=e/f-3/(2H). No other late bit produces a single atom at this exact centre.
  const xn=2n*H*e-3n*f,xd=2n*H*f;
  for(const z of cwords)if(z.m===(1<<i)){
    const val=anchorF*z.num,den=anchorM*z.den;
    check((xn*H+xd)*den<val*xd*H && val*xd*H<(xn*H+2n*xd)*den,'actual interior late-prime window');
    check(2n*H*(val*xd-xn*den)===3n*xd*den,'centred atom');
    check(z.w*(q-1n)===prod(cand.map(p=>p-1)),'one-mark odds');
    markedExamples++;
  }
}
const result={fullPrimeWords:whole.length,seedTests,cylinderTests,embeddingTests,stoppedBeforeEnd,
 markedExamples,lateWords:lt.length,insertionTests,tiltChecks,forcedZeros,endpointAppearances:endpoints};
console.log(JSON.stringify(result,null,2));
