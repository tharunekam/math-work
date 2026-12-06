"use strict";

function elementary(weights, degree) {
  const e = Array(degree + 1).fill(0n);
  e[0] = 1n;
  for (const w of weights) for (let j = degree; j > 0; --j) e[j] += w * e[j-1];
  return e;
}
function bits(x) {
  const out = [];
  while (x) { const w = x & -x; out.push(w); x -= w; }
  return out;
}
function sum(xs) { return xs.reduce((a,b) => a+b,0n); }
function positive(x) { return x<0n ? 0n : x; }
function assert(ok) { if (!ok) throw Error("verification failed"); }
function newton(x) {
  const p = [0n,0n,0n,0n,0n], e = [1n];
  for (const v of bits(x)) {
    let t=1n;
    for(let k=1;k<=4;++k) { t*=v; p[k]+=t; }
  }
  for(let k=1;k<=4;++k) {
    let t=0n;
    for(let j=1;j<=k;++j) t+=(j%2?1n:-1n)*p[j]*e[k-j];
    assert(t%BigInt(k)===0n);
    e.push(t/BigInt(k));
  }
  return e;
}
function enclosure(head, evaluate) {
  const lo = evaluate(head), hi = lo.map((_,i) => sum(lo.slice(0,i+1)));
  return {lo,hi};
}
function cover(evaluate) {
  const counts = [0,0,0], largest = [null,null,null], fourth = [], magnitudes = [0n,0n,0n];
  for(let S=256n;S<512n;++S) {
    const a=enclosure(S,evaluate);
    for(let j=0;j<3;++j) {
      const p=enclosure(3n*S+BigInt(j),evaluate);
      const Du=12n*a.hi[2]-2n*p.lo[2], Dl=positive(12n*a.lo[2]-2n*p.hi[2]);
      const Eu=60n*a.hi[3]-6n*p.lo[3]-6n*S*Dl;
      const El=positive(60n*a.lo[3]-6n*p.hi[3]-6n*(S+1n)*Du);
      const Fu=360n*a.hi[4]-24n*p.lo[4]-6n*p.lo[2]*Dl-6n*S*El;
      const upperNegative = [
        2n*p.hi[2]-12n*a.lo[2],
        Du>=0n ? 6n*p.hi[3]+6n*(S+1n)*Du-60n*a.lo[3] : 0n,
        Du>=0n && Eu>=0n ? 24n*p.hi[4]+6n*p.hi[2]*Du+Du*Du+6n*(S+1n)*Eu-360n*a.lo[4] : 0n
      ];
      for(let i=0;i<3;++i) if(upperNegative[i]>magnitudes[i]) magnitudes[i]=upperNegative[i];
      const bounds=[Du,Eu,Fu], k=bounds.findIndex(v=>v<0n);
      assert(k>=0);
      ++counts[k];
      if(largest[k]===null || bounds[k]>largest[k]) largest[k]=bounds[k];
      if(k===2) fourth.push([Number(S),j,Fu.toString()]);
    }
  }
  assert(magnitudes[0]<2n*512n**2n && magnitudes[1]<8n*512n**3n && magnitudes[2]<2n*512n**4n);
  return {counts,largestAcceptedUpper:largest.map(String),upperNegativeMagnitudes:magnitudes.map(String),fourthCases:fourth};
}
function coefficients(A) {
  const a=elementary(bits(A),4), p=elementary(bits(3n*A),4);
  const D=12n*a[2]-2n*p[2];
  if(D<0n) return [3n*A,D];
  const E=60n*a[3]-6n*p[3]-6n*A*D;
  if(E<0n) return [3n*A,D,E];
  const F=360n*a[4]-24n*p[4]-6n*p[2]*D-2n*elementary(bits(D),2)[2]-6n*A*E;
  assert(F<0n);
  return [3n*A,D,E,F];
}
function moment(d, weights) {
  const e=elementary(weights,weights.length);
  let out=0n, f=1n;
  for(let i=0;i<e.length;++i) { out+=f*e[i]; f*=BigInt(d+i); }
  return out;
}
// Every atom is divisible by M. Terms of subset size at least 5 vanish modulo M^5.
function lowMoment(d, weights, mod) {
  const e=elementary(weights,4);
  let out=0n, f=1n;
  for(let i=0;i<=4;++i) { out+=e[i]*f; f*=BigInt(d+i); }
  return out%mod;
}
function testActual(A, useFull) {
  const T=bits(A),w=A.toString(2).length,n=T.length,R=4*w+1+Math.min(Math.ceil(5*n/16),Math.ceil(5*w/32)),M=1n<<BigInt(R);
  const mod=M**5n, ws=T.map(v=>M*v);
  const exceptional = useFull ? moment(3,ws) : lowMoment(3,ws,mod);
  const coeff=coefficients(A),ordinary=[];
  let scale=1n;
  for(let i=0;i<coeff.length;++i) {
    scale*=M;
    const actual=exceptional-(useFull?moment(1,ordinary):lowMoment(1,ordinary,mod));
    assert(actual%scale===0n);
    const digit=((actual/scale)%M+M)%M;
    assert(digit===(coeff[i]+M)%M);
    if(coeff[i]>=0n) {
      assert(coeff[i]<M);
      ordinary.push(...bits(digit).map(z=>z*scale));
    } else {
      const j=i+1,q=bits(digit).length;
      assert(q>=R-j*w-[0,0,1,3,1][j]);
      if(j===4) assert(4*bits(3n*A).length+16*q>=5*n);
      else if(j===2) assert(q>=n+2); else assert(q>=w-1);
      if(useFull) {
        const highProduct=bits(digit).reduce((prod,v)=>prod*v*scale,1n);
        const lowProduct=bits(3n*A).reduce((prod,v)=>prod*v*M,1n);
        assert(highProduct*(j===4?lowProduct:1n)>exceptional);
      }
    }
  }
  return coeff.length;
}
function testRemote(A) {
  const t=bits(A), w=A.toString(2).length, R=8*w+8, M=1n<<BigInt(R);
  const a=Math.floor((4*R*R-3)/6), h=[a,a+1];
  assert(a>=5*R && 3*(2*a+1)<=4*R*R);
  const coeff=coefficients(A), i=coeff.length, rs=coeff[i-1], digit=(rs+M)%M;
  const forced=bits(digit).map(v=>i*R+v.toString(2).length-1);
  const T=t.map(v=>R+v.toString(2).length-1).concat(h);
  assert(forced.length>=T.length+2 && forced.reduce((x,y)=>x+y,0)>T.reduce((x,y)=>x+y,0));
  const exceptional=moment(3,T.map(v=>1n<<BigInt(v)));
  const lower=t.map(v=>v*M);
  assert(exceptional%(M**5n)===lowMoment(3,lower,M**5n));
  return i;
}
function verify() {
  const primary=cover(x=>elementary(bits(x),4));
  const secondary=cover(newton);
  assert(JSON.stringify(primary)===JSON.stringify(secondary));
  const signs=[0,0,0], full=[0,0,0], modular=[0,0,0];
  for(let A=1n;A<65536n;A+=2n) {
    ++signs[coefficients(A).length-2];
    if(A<2048n || A%331n===1n) ++full[testActual(A,true)-2];
  }
  for(let w=17;w<=193;w+=4) {
    const scale=1n<<BigInt(w);
    for(const A of [scale-1n,7n*scale/8n-1n,223n*scale/256n+1n,(2n*scale/3n)|1n]) ++modular[testActual(A,false)-2];
  }
  for (const w of [31,97,257,509,1021]) {
    const scale=1n<<BigInt(w), A=(23n*scale/32n)|1n;
    ++modular[testActual(A,false)-2];
  }
  const remote=[0,0,0];
  for(let A=1n;A<512n;A+=2n) ++remote[testRemote(A)-2];
  return {topBits:9,prefixPairs:768,cover:primary,negativeDegreesOnOddMasksBelow65536:signs,
    fullIntegerMomentChecks:full,modularMomentChecks:modular,remoteFullIntegerChecks:remote,largestModularSourceWidth:1021,
    translationRule:"R >= 4*w + 1 + min(ceil(5*n/16),ceil(5*w/32))",requiredParity:"none"};
}
if(typeof module!=="undefined" && !module.parent) process.stdout.write(JSON.stringify(verify(),null,2)+"\n");

if (typeof module!=="undefined") module.exports={bits,elementary,enclosure,newton,moment,lowMoment};
