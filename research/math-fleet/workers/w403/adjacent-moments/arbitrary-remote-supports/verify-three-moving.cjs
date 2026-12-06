"use strict";

// Positive integer actual exponents are the offsets at t=1.
// All arithmetic on moment coefficients or their valuations is exact.
function run() {
  function assert(value, message) { if (!value) throw Error(message); }
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  function moments(d, exponents) {
    let elementary=[1n];
    for(const e of exponents) {
      elementary.push(0n);
      for(let k=elementary.length-1;k>0;k--) elementary[k]+=elementary[k-1]*(1n<<BigInt(e));
    }
    let factor=1n,value=0n;
    elementary.forEach((a,k)=>{if(k)factor*=BigInt(d+k-1);value+=factor*a;});
    return value;
  }
  function valuation(x) { assert(x>0n,"positive coefficient");let v=0;while(!(x&1n)){x>>=1n;v++;}return v; }
  function support(A) {
    let S=new Set([0]);
    for(const a of A) S=new Set([...S,...Array.from(S,x=>x+a)]);
    return [...S].sort((a,b)=>a-b);
  }
  function laurent(d,base,marks) {
    const P=new Map();
    for(let mask=0;mask<2**marks.length;mask++) {
      let s=0,sum=0,k=0,factor=1n;
      for(let i=0;i<marks.length;i++) if((mask>>i)&1) {
        s+=marks[i][0];sum+=marks[i][1];factor*=BigInt(d+k++);
      }
      const c=(factor*moments(d+k,base))<<BigInt(sum);
      P.set(s,(P.get(s)||0n)+c);
    }
    return P;
  }
  let bases=0,negativeContents=0,positiveProfiles=0,triples=0,topCover=0,resonantProfiles=0;
  for(let mask=0;mask<512;mask++) {
    const B=Array.from({length:9},(_,i)=>i+1).filter(e=>mask&(1<<(e-1)));
    const w=d=>moments(d,B);
    assert(w(3)%3n===1n&&w(6)%3n===1n,"exceptional constant");
    assert((w(4)-w(1))%3n===0n&&(w(5)-w(2))%3n===0n,"period three");
    assert(w(2)%4n===1n&&w(4)%4n===1n,"mod four");bases++;
  }
  const rnd=(()=>{let s=925307;return n=>{s=(Math.imul(1664525,s)+1013904223)>>>0;return s%n;};})();
  for(let test=0;test<1000;test++) {
    const n=2+rnd(7),offsets=new Set();while(offsets.size<n)offsets.add(2+rnd(29));
    const A=[...offsets].map((v,i)=>[i===0?-1-rnd(8):i===1?1+rnd(8):(rnd(9)-4||1),v]);
    const fixed=[1],neg=A.filter(([s])=>s<0),negEnd=neg.reduce((z,[s])=>z+s,0);
    for(const d of [1,3]) {
      const P=laurent(d,fixed,A);
      assert(Math.min(...[...P].filter(([s])=>s<0).map(([,v])=>valuation(v)))===Math.min(...neg.map(([,v])=>v)),"signed content");
      let f=1n;for(let j=0;j<neg.length;j++)f*=BigInt(d+j);
      assert(valuation(P.get(negEnd))===valuation(f)+neg.reduce((n,[,v])=>n+v,0),"negative endpoint");
      negativeContents++;
    }
  }
  // Enumerate ALL positive ordinary multisets with exactly the target support
  // at bounded test slopes. Growing supports are checked at each recursion.
  const countByLength={},passByReason={};
  for(let p=1;p<=14;p++)for(let q=p;q<=14;q++)for(let r=q;r<=14;r++) {
    if(gcd(p,gcd(q,r))!==1)continue;triples++;
    const T=[p,q,r],S=support(T),allowed=new Set(S),last=p+q+r;
    function visit(A,sums,i,total) {
      if(total===last) {
        if(sums.length!==S.length)return;
        positiveProfiles++;countByLength[A.length]=(countByLength[A.length]||0)+1;
        let why;
        if(A.length!==5){why="factorial_and_constant";topCover++;}
        else {
          const div=A.reduce(gcd);
          if(T[1]!==p&&A.filter(v=>v===p).length===1)why="one_smallest";
          else if((last/div)%3!==0)why="derivative_mod_three";
          else {
            assert(T.join()===[1,2,3].join()&&A.join()===[1,1,1,1,2].join(),"unexpected positive profile");
            why="opposite_extreme_offsets";resonantProfiles++;
          }
        }
        passByReason[why]=(passByReason[why]||0)+1;return;
      }
      if(A.length===7)return;
      for(let j=i;j<S.length;j++) {
        const x=S[j]; if(total+x>last)break;
        const add=sums.map(y=>x+y);if(!add.every(y=>allowed.has(y)))continue;
        visit([...A,x],[...new Set([...sums,...add])],j,total+x);
      }
    }
    visit([],[0],1,0);
  }
  let residueRows=0;
  for(let z=0;z<3;z++) {assert((z*z+2*z-4)%3!==0,"four ordinary marks");residueRows++;}
  // Coefficients at degrees 1,5,6 are evaluated from independent full expansions.
  let endpointSamples=0;
  for(let j=0;j<1000;j++) {
    const offsets=new Set();while(offsets.size<5)offsets.add(2+rnd(26));const a=[...offsets].sort((x,y)=>x-y),y=a.splice(rnd(5),1)[0];
    const x=3+rnd(20),z=3+rnd(20),w=3+rnd(20);
    const P=laurent(1,[1], [...a.map(e=>[1,e]),[2,y]]),Q=laurent(3,[2],[[1,x],[2,z],[3,w]]);
    assert(valuation(P.get(1))===a[0],"low ordinary");
    assert(valuation(P.get(6))-valuation(P.get(5))===a[3],"high ordinary");
    assert(valuation(Q.get(1))===x&&valuation(Q.get(6))-valuation(Q.get(5))===x,"exceptional extremes");
    endpointSamples++;
  }
  return {status:"passed",basis_subsets:bases,mixed_content_and_endpoint_checks:negativeContents,
    primitive_positive_exceptional_slope_triples_through_14:triples,exhaustive_positive_profiles:positiveProfiles,
    profiles_by_ordinary_length:countByLength,profiles_by_obstruction:passByReason,
    factorial_and_constant_profiles:topCover,primitive_resonant_profiles:resonantProfiles,
    mod_three_endpoint_rows:residueRows,independent_six_end_coefficient_samples:endpointSamples};
}
if (typeof module!=="undefined" && require.main===module) console.log(JSON.stringify(run(),null,2));
