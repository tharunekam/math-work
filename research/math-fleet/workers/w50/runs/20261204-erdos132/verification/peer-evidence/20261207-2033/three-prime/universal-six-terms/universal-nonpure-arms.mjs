import {detSingle,reducedOrders,factor,split} from './orbit-sieve.mjs';
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const mod=(a,n)=>(a%n+n)%n;
const signed=(a,n)=>{const t=mod(a,n);return 2*t>n?t-n:t;};
const powers=[1,19,23,31,37];
export function censusArms(first,last){
 const orders=reducedOrders(detSingle).orders,rows=[],physical=[];
 for (const N of orders.slice(first,last)){
  const pps=factor(N);if(pps.length<2||30%N===0)continue;
  const L=N%2?2*N:N,step=L/N,units=[],mixed=Array.from({length:N},(_,i)=>factor(N/gcd(i,N)).length>=2);
  for(let t=1;t<N;t++)if(gcd(t,N)===1)units.push(t);
  if(powers.some(h=>gcd(h,L)!==1))throw Error('nonunit Galois power');
  const fields=[];
  function field(serial){if(fields[serial])return fields[serial];const F=split(L,serial),{ell,pow,W}=F,primes=factor(ell-1);let g=2;
   while(primes.some(([p])=>pow(g,(ell-1)/p)===1))g++;
   const log=new Int32Array(ell).fill(-1);let v=1;for(let i=0;i<ell-1;i++){if(log[v]>=0)throw Error('discrete log repeats');log[v]=i;v=v*g%ell;}if(v!==1)throw Error('generator');F.log=log;fields[serial]=F;return F;
  }
  function nonsingular(d,from){for(let serial=from;serial<100;serial++){const F=field(serial),{ell,pow,W}=F;
    if(powers.every(h=>[h,-h].every(j=>pow(mod(1-W[mod(d*j,N)*step],ell),N)!==1)))return [F,serial];}throw Error('split prime search exhausted');}
  const cnt={N,pins:0,referenceRays:0,matchedPairs:0,primitiveMixed:0,doubleSplit:0,physical:0,splitPrimes:[]};
  const orbitOut=new Set;
  for(let d=1;d<N;d++)if(N%d===0&&mixed[d]&&N/d!==6){
   cnt.pins++;const [F,serial]=nonsingular(d,0);cnt.splitPrimes.push([d,F.ell]);const groups=new Map;
   function signature(b,field){const {ell,W,log}=field,M=ell-1;let sig='',s0=0;for(const h of powers){const u=mod(1-W[mod(h*d,N)*step]-W[mod(h*b,N)*step],ell),v=mod(1-W[mod(-h*d,N)*step]-W[mod(-h*b,N)*step],ell);
    if(u===0||v===0)throw Error('split-prime singular');const s=mod(log[u]-log[v],M);if(h===1){s0=s;sig=String(s%(M/L));}else sig+=','+mod(s-h*s0,M);}
    return sig;}
   for(let b=1;b<N;b++){if(!mixed[b]||N/gcd(b,N)===6||mod(b+d,N)===0)continue;
    const sig=signature(b,F),old=groups.get(sig);if(old)old.push(b);else groups.set(sig,[b]);cnt.referenceRays++;}
   let second;const memo=new Map;
   for(const entries of groups.values())for(let s=0;s<entries.length;s++)for(let t=s+1;t<entries.length;t++){
    const b=entries[s],c=entries[t];cnt.matchedPairs++;
    if(gcd(gcd(gcd(b,c),d),N)!==1||!mixed[c-b]||N/gcd(c-b,N)===6)continue;
    cnt.primitiveMixed++;if(!second)second=nonsingular(d,serial+1)[0];
    const sig2=i=>{if(!memo.has(i))memo.set(i,signature(i,second));return memo.get(i);};
    if(sig2(b)!==sig2(c))continue;cnt.doubleSplit++;
    for(const k of units){let B=signed(k*b,N),C=signed(k*c,N),Q=signed(k*d,N);if(6*Math.max(Math.abs(B),Math.abs(C),Math.abs(Q),Math.abs(B-C))>=N)continue;
     if(Q<0){Q=-Q;B=-B;C=-C;}if(B>C)[B,C]=[C,B];
     function pure(v){if(v===-Q)return true;if(30*v%N||30*Q%N)return false;const x=30*v/N,y=30*Q/N;return (x===-4&&(y===2||y===3))||(y===4&&(x===-2||x===-3));}
     if(pure(B)||pure(C))continue;const tag=[B,C,Q].join(',');if(!orbitOut.has(tag)){orbitOut.add(tag);physical.push([N,B,C,Q]);cnt.physical++;}}
   }
  }rows.push(cnt);
 }return {rows,physical};
}
