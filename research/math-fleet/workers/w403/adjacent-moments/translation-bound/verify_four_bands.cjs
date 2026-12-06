"use strict";
const {bits, elementary, enclosure, newton, moment, lowMoment} = require("./verify_translation_bound.cjs");
function assert(ok) { if (!ok) throw Error("verification failed"); }
function pos(x) { return x<0n ? 0n : x; }
function cover(evalHead) {
  const bounds=[0n,0n,512n,262144n,134217728n];
  const counts=[0,0,0], least=[null,null,null], mag=[0n,0n,0n], last=[];
  for(let s=256n;s<512n;++s) {
    const a=enclosure(s,evalHead);
    for(let j=0;j<3;++j) {
      const p=enclosure(3n*s+BigInt(j),evalHead);
      const dl=12n*a.lo[2]-2n*p.hi[2];
      const du=12n*a.hi[2]+3n*bounds[2]-2n*p.lo[2];
      const el=60n*a.lo[3]-6n*p.hi[3]-6n*(s+1n)*du;
      const eu=60n*a.hi[3]+12n*(s+1n)*bounds[2]+3n*bounds[3]-6n*p.lo[3]-6n*s*pos(dl);
      const extra=60n*a.hi[2]*bounds[2]+6n*bounds[2]**2n+12n*(s+1n)*bounds[3]+3n*bounds[4];
      const fu=360n*a.hi[4]+extra-24n*p.lo[4]-6n*p.lo[2]*pos(dl)-6n*s*pos(el);
      const up=[du,eu,fu], k=up.findIndex(z=>z<0n);
      assert(k>=0);
      ++counts[k];
      if(least[k]===null || least[k]<up[k]) least[k]=up[k];
      if(k===2) last.push([Number(s),j,fu.toString()]);
      const minus=[-dl,du>=0n?-el:0n,(du>=0n&&eu>=0n)?
         24n*p.hi[4]+6n*p.hi[2]*du+du*du+6n*(s+1n)*eu-360n*a.lo[4]:0n];
      for(let i=0;i<3;++i) if(minus[i]>mag[i]) mag[i]=minus[i];
    }
  }
  assert(mag[0]<2n*512n**2n && mag[1]<8n*512n**3n && mag[2]<2n*512n**4n);
  return {counts,largestAcceptedUpper:least.map(String),upperNegativeMagnitudes:mag.map(String),fourthCases:last};
}
function coefficients(A,B,C,D) {
  const u=elementary(bits(A),4), p=elementary(bits(3n*A),4);
  const v2=12n*u[2]+3n*B-2n*p[2];
  if(v2<0n) return [3n*A,v2];
  const v3=60n*u[3]+12n*A*B+3n*C-6n*p[3]-6n*A*v2;
  if(v3<0n) return [3n*A,v2,v3];
  const source4=360n*u[4]+60n*u[2]*B+12n*elementary(bits(B),2)[2]+12n*A*C+3n*D;
  const v4=source4-24n*p[4]-6n*p[2]*v2-2n*elementary(bits(v2),2)[2]-6n*A*v3;
  assert(v4<0n);
  return [3n*A,v2,v3,v4];
}
function replay(A,B,C,D,withTail) {
  const source=[A,B,C,D],w=A.toString(2).length,R=8*w+8+(withTail?1:0),M=1n<<BigInt(R),mod=M**5n;
  const lowWeights=[];
  for(let i=0;i<4;++i) for(const v of bits(source[i])) lowWeights.push(v*(M**BigInt(i+1)));
  const weights=lowWeights.slice();
  if(withTail) {
    const q=Math.floor((R*R-8)/16);
    assert(q>=5*R && 8*(2*q+1)<=R*R);
    weights.push(1n<<BigInt(q),1n<<BigInt(q+1));
  }
  const exact=moment(3,weights), coeff=coefficients(A,B,C,D);
  assert(exact%mod===lowMoment(3,lowWeights,mod));
  const ord=[];
  for(let i=0;i<coeff.length;++i) {
    const d=i+1,scale=M**BigInt(d);
    const rem=exact-lowMoment(1,ord,mod);
    assert(rem%scale===0n);
    const digit=((rem/scale)%M+M)%M;
    assert(digit===(coeff[i]+M)%M);
    if(coeff[i]>=0n) ord.push(...bits(digit).map(v=>v*scale));
    else {
      const marks=bits(digit).map(v=>v*scale);
      assert(2*marks.length>=R);
      assert(2*marks.reduce((s,v)=>s+v.toString(2).length-1,0)>=3*R*R);
      assert(marks.reduce((prod,v)=>prod*v,1n)>exact);
    }
  }
  return coeff.length;
}
function verify() {
  const x=cover(v=>elementary(bits(v),4));
  assert(JSON.stringify(x)===JSON.stringify(cover(newton)));
  const dense=[0,0,0],sparse=[0,0,0],gap=[0,0,0];
  for(let A=257n;A<512n;A+=2n) {
    ++dense[replay(A,511n,511n,511n,false)-2];
    ++sparse[replay(A,A^511n,(A*157n)%512n,(A*211n)%512n,false)-2];
    ++gap[replay(A,A%8n,0n,511n,true)-2];
  }
  return {headBits:9,universalPrefixPairs:768,cover:x,
    completeIntegerChecks:{fullThreeUpperBands:dense,irregularUpperBands:sparse,withDistantAdjacentPair:gap},
    lowerWidth:9,minimumExponent:"8*w+8",farTailSumBound:"R^2/8"};
}
if(!module.parent) process.stdout.write(JSON.stringify(verify(),null,2)+"\n");
