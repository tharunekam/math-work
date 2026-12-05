'use strict';

// Exact classification of odd squarefree Euler products at three rational centres.
// Run with Node.js >=18. There are no third-party dependencies.
const Lucas = {"1445723":{"factors":{"2":1,"113":1,"6397":1},"bases":{"2":"2","113":"2","6397":"2"}},"2858503":{"factors":{"2":1,"3":1,"53":1,"89":1,"101":1},"bases":{"2":"3","3":"2","53":"2","89":"2","101":"2"}},"9052859":{"factors":{"2":1,"47":1,"193":1,"499":1},"bases":{"2":"2","47":"2","193":"2","499":"2"}},"22605091":{"factors":{"2":1,"3":1,"5":1,"23":1,"181":2},"bases":{"2":"2","3":"7","5":"2","23":"2","181":"2"}},"25234921":{"factors":{"2":3,"3":2,"5":1,"191":1,"367":1},"bases":{"2":"7","3":"2","5":"2","191":"2","367":"2"}},"28319959":{"factors":{"2":1,"3":2,"739":1,"2129":1},"bases":{"2":"3","3":"2","739":"2","2129":"2"}},"91329881":{"factors":{"2":3,"5":1,"83":1,"27509":1},"bases":{"2":"3","5":"2","83":"2","27509":"2"}},"4294967291":{"factors":{"2":1,"5":1,"19":1,"22605091":1},"bases":{"2":"2","5":"2","19":"2","22605091":"2"}},"4294967311":{"factors":{"2":1,"3":2,"5":1,"131":1,"364289":1},"bases":{"2":"3","3":"2","5":"2","131":"2","364289":"2"}},"15757639861":{"factors":{"2":2,"3":1,"5":1,"401":1,"654931":1},"bases":{"2":"2","3":"2","5":"2","401":"2","654931":"2"}},"1229782942255939601":{"factors":{"2":4,"5":2,"17":1,"23":1,"499":1,"15757639861":1},"bases":{"2":"3","5":"3","17":"2","23":"2","499":"2","15757639861":"2"}},"770636101400213":{"factors":{"2":2,"53":1,"401539":1,"9052859":1},"bases":{"2":"2","53":"2","401539":"2","9052859":"2"}},"88962710886098567818446141338419129":{"factors":{"2":3,"3":1,"13":1,"59":1,"3793":1,"65519":1,"25234921":1,"770636101400213":1},"bases":{"2":"17","3":"2","13":"2","59":"2","3793":"2","65519":"2","25234921":"2","770636101400213":"2"}},"107080087791078487768117121":{"factors":{"2":7,"5":1,"7":1,"199":1,"439":1,"16631":1,"580901":1,"28319959":1},"bases":{"2":"3","5":"2","7":"2","199":"2","439":"2","16631":"2","580901":"2","28319959":"2"}},"856640702328627902144936969":{"factors":{"2":3,"107080087791078487768117121":1},"bases":{"2":"3","107080087791078487768117121":"2"}},"88962710886098567818446141338419231":{"factors":{"2":1,"3":1,"5":1,"7":1,"11":2,"61":1,"67":1,"856640702328627902144936969":1},"bases":{"2":"3","3":"3","5":"2","7":"2","11":"2","61":"2","67":"2","856640702328627902144936969":"2"}},"21210092261":{"factors":{"2":2,"5":1,"7":1,"53":1,"2858503":1},"bases":{"2":"2","5":"2","7":"2","53":"2","2858503":"2"}},"36590139405395056517263":{"factors":{"2":1,"3":1,"191":1,"9431":1,"159617":1,"21210092261":1},"bases":{"2":"3","3":"2","191":"2","9431":"2","159617":"2","21210092261":"2"}},"88962710886098567818446141338419261":{"factors":{"2":2,"3":2,"5":1,"9343":1,"1445723":1,"36590139405395056517263":1},"bases":{"2":"2","3":"2","5":"2","9343":"2","1445723":"2","36590139405395056517263":"2"}},"1229782942255939559":{"factors":{"2":1,"31583":1,"213173":1,"91329881":1},"bases":{"2":"11","31583":"2","213173":"2","91329881":"2"}}};
const sieveLimit = 1_000_000;
const smallPrime = new Uint8Array(sieveLimit+1);
smallPrime.fill(1, 2);
for (let p=2; p*p<=sieveLimit; ++p) {
  if (smallPrime[p]) {
    for (let n=p*p; n<=sieveLimit; n+=p) smallPrime[n]=0;
  }
}
const primeTable=[];
for (let p=2; p<=sieveLimit; ++p) {
  if (smallPrime[p]) primeTable.push(p);
}
function requireFact(condition, why) {
  if (!condition) throw new Error(why);
}
function gcd(a,b) {
  if (a<0n) a=-a;
  while (b) [a,b]=[b,a%b];
  return a;
}
function powerMod(base, exponent, modulus) {
  let value=1n;
  while (exponent) {
    if (exponent&1n) value=value*base%modulus;
    base=base*base%modulus;
    exponent>>=1n;
  }
  return value;
}
function isqrt(n) {
  if (n<2n) return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  while (true) {
    const y=(x+n/x)/2n;
    if (y>=x) return x;
    x=y;
  }
}
const proved=new Set();
function provePrime(n) {
  if (n<=BigInt(sieveLimit)) {
    requireFact(smallPrime[Number(n)], 'sieved composite '+n);
    return;
  }
  if (proved.has(n)) return;
  const cert=Lucas[n], n1=n-1n;
  requireFact(cert, 'missing Lucas data for '+n);
  let product=1n;
  for (const [pText,e] of Object.entries(cert.factors)) {
    const p=BigInt(pText), a=BigInt(cert.bases[pText]);
    provePrime(p);
    product*=p**BigInt(e);
    requireFact(powerMod(a,n1,n)===1n &&
      gcd(powerMod(a,n1/p,n)-1n,n)===1n, 'invalid Lucas congruence '+n);
  }
  requireFact(product===n1, 'incorrect n-1 factorization '+n);
  proved.add(n);
}
// A false answer proves composite. A true answer only admits a search branch.
// Any surviving terminal pattern is later verified strictly by Lucas or sieve.
function possiblePrime(n) {
  if (n<=BigInt(sieveLimit)) return n>=2n && !!smallPrime[Number(n)];
  if (!(n&1n)) return false;
  for (const k of primeTable) {
    if (k>1100) break;
    if (n%BigInt(k)===0n) return false;
  }
  let d=n-1n, s=0;
  while (!(d&1n)) { d>>=1n; ++s; }
  for (const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]) {
    if (a%n===0n) continue;
    let b=powerMod(a,d,n);
    if (b===1n || b===n-1n) continue;
    let witnessedMinusOne=false;
    for (let j=1; j<s; ++j) {
      b=b*b%n;
      if (b===n-1n) { witnessedMinusOne=true; break; }
    }
    if (!witnessedMinusOne) return false;
  }
  return true;
}
function eachCandidate(lo,hi,visit) {
  if (lo>hi) return;
  let i=0,j=primeTable.length;
  while (i<j) {
    const k=Math.floor((i+j)/2);
    if (BigInt(primeTable[k])<lo) i=k+1; else j=k;
  }
  for (;i<primeTable.length && BigInt(primeTable[i])<=hi; ++i) {
    visit(BigInt(primeTable[i]));
  }
  const start=lo>BigInt(sieveLimit)?lo:BigInt(sieveLimit+1);
  for (let n=start|1n;n<=hi;n+=2n) if (possiblePrime(n)) visit(n);
}
function reduced(n,d) {
  const g=gcd(n,d);
  return (n/g).toString()+'/'+(d/g).toString();
}
function classify(a,b,rank,seed) {
  requireFact(b%2n===0n && a%2n===1n, 'odd defect hypothesis');
  let A=1n,d=1n;
  for (const p of seed) { provePrime(p); A*=p-1n; d*=p; }
  const E=b*A-a*d;
  requireFact(E>0n && seed.length===rank-1,'candidate seed');
  const q=b*A/E;
  let left=b*A%E===0n?q-1n:q, right=q+1n;
  while (!possiblePrime(left)) --left;
  while (!possiblePrime(right)) ++right;
  provePrime(left); provePrime(right);
  const h1=b*A-E*left, v1=b*d*left, h2=E*right-b*A, v2=b*d*right;
  let [h,v]=h1*v2>h2*v1?[h1,v1]:[h2,v2];
  const common=gcd(h,v); h/=common; v/=common;
  const thresholds=[(v+b*h-1n)/(b*h)];
  for (let j=1; j<=rank; ++j) {
    thresholds.push(isqrt((thresholds[j-1]-1n)/(2n*b*BigInt(j)))+1n);
    requireFact(thresholds[j]<=thresholds[j-1] &&
      2n*b*h*(thresholds[j]-1n)<=v,'threshold induction');
  }
  const visited=Array(rank).fill(0), ranges=Array(rank+1).fill(0);
  const maxWidth=Array(rank+1).fill(0n), hits=[];
  function walk(factors,A,d) {
    const j=rank-factors.length, E=b*A-a*d;
    ++visited[factors.length];
    requireFact((E<0n?-E:E)*v>b*d*h,'unexpected proper-prefix hit');
    if (E<0n || d<thresholds[j]) return;
    const last=factors.length?factors[factors.length-1]:2n;
    let lo=last+1n, hi=b*A*BigInt(j)*v/(E*v-b*d*h);
    if (j===1) {
      const lower=(b*A*v+E*v+b*d*h-1n)/(E*v+b*d*h);
      if (lower>lo) lo=lower;
      eachCandidate(lo,hi,p=>{
        const defect=E*p-b*A, denom=b*d*p, gap=defect<0n?-defect:defect;
        requireFact(gap>0n && gap*v<=h*denom,'terminal interval incorrect');
        const support=factors.concat(p);
        for (const r of support) provePrime(r);
        hits.push({support:support.map(String), signed_gap:reduced(defect,denom),
          defect:String(defect), gapNumerator:gap, gapDenominator:denom});
      });
      return;
    }
    // A below-target penultimate prefix must already miss the candidate window.
    requireFact(b*d*hi*h<v,'intermediate denominator guard');
    const lower=(b*A+E)/E;
    if (lower>lo) lo=lower;
    for (let i=0;i<16 && lo<=hi;++i) {
      const T=thresholds[j-2];
      const slack=(b*d*hi*h*T+BigInt(j-1)*b*A*(hi-1n)*d*hi*v)/(v*T);
      const upper=(b*A+slack)/E;
      if (upper>=hi) break;
      hi=upper;
    }
    if (lo<=hi) {
      ++ranges[j];
      if (hi-lo+1n>maxWidth[j]) maxWidth[j]=hi-lo+1n;
    }
    eachCandidate(lo,hi,p=>walk(factors.concat(p),A*(p-1n),d*p));
  }
  walk([],1n,1n);
  const winners={};
  for (const sign of [-1,1]) {
    const side=hits.filter(x=>BigInt(x.defect)*BigInt(sign)>0n);
    requireFact(side.length,'missing side');
    let best=side[0];
    for (const x of side) {
      if (x.gapNumerator*best.gapDenominator<best.gapNumerator*x.gapDenominator) best=x;
    }
    winners[sign]=side.filter(x=>x.gapNumerator*best.gapDenominator===best.gapNumerator*x.gapDenominator).map(x=>x.signed_gap);
  }
  for (const x of hits) { delete x.gapNumerator; delete x.gapDenominator; }
  return {centre:reduced(a,b),rank,seed:seed.map(String),seedNeighbors:[String(left),String(right)],
    commonRadius:reduced(h,v),visited,positiveRanges:ranges,maxWidth:maxWidth.map(String),
    winners,closedBand:hits};
}
const F=[3n,5n,17n,257n,65537n,4294967311n,1229782942255939601n];
const result=[classify(1n,2n,6,F.slice(0,5)),classify(1n,2n,7,F.slice(0,6)),
  classify(1n,2n,8,F),classify(3n,4n,7,F.filter(p=>p!==3n)),
  classify(5n,8n,7,F.filter(p=>p!==5n))];
console.log(JSON.stringify(result,null,2));
