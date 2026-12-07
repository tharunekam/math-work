// Run with Node: node quartic-input-search.mjs
// Each decimal block is traversed through its possible inverse input digits.
// The high-terminal calculation recovers the leading cubic coefficient directly.
function ensure(ok,label) { if(!ok) throw new Error(label); }
function exactInteger(x,label) {
  ensure(Number.isSafeInteger(x),label);
  return x;
}
// In this ranges-only forward walk all emitted words have at most 12 digits.
function walkSuffix(word,start) {
  let endpoints=[start],words=[0];
  for(const ch of word) {
    const difference=Number(ch),following=[],emitted=[];
    for(let i=0;i<endpoints.length;i++) {
      const old=endpoints[i],prefix=words[i]*10;
      if(old>=difference) { following.push(old-difference); emitted.push(prefix+old-difference); }
      if(difference && old+difference<=9) { following.push(old+difference); emitted.push(prefix+old+difference); }
    }
    endpoints=following;
    words=emitted;
    if(!endpoints.length) break;
  }
  return words;
}
function terminalStates(lo,hi) {
  const states=[];
  for(let c=lo;c<=hi;c++) {
    const W=exactInteger(c*(c+1)/2,"triangular constant"),word=String(W);
    const scale=10**word.length;
    for(let q=0;q<=9;q++) for(const G of walkSuffix(word,q)) {
      const B0=exactInteger(9+exactInteger(72*G,"low word")-exactInteger(8*q*scale,"low tail"),"constant radicand");
      if(B0<=0) continue;
      const r=Math.floor(Math.sqrt(B0));
      const rSquared=exactInteger(r*r,"lower root square");
      const nextSquared=exactInteger((r+1)*(r+1),"upper root square");
      ensure(rSquared<=B0 && B0<nextSquared,"exact floor root bracket");
      if(rSquared===B0) states.push({c,q,r});
    }
  }
  return states;
}
// Reverse each edge of the next prescribed nonzero block. E records the
// signed jumps in ordinary place value, with the last jump in the units.
function invertFirstBlock(V,end) {
  let digits=[end],signed=[0],place=1;
  while(V>0 && digits.length) {
    const d=V%10,previous=[],sums=[];
    V=Math.floor(V/10);
    for(let i=0;i<digits.length;i++) {
      const q=digits[i];
      if(q>=d) { previous.push(q-d); sums.push(signed[i]+d*place); }
      if(d && q+d<=9) { previous.push(q+d); sums.push(signed[i]-d*place); }
    }
    digits=previous;
    signed=sums;
    place*=10;
  }
  return digits.map((digit,i)=>({digit,E:exactInteger(signed[i],"signed word")}));
}
// A signed jump word E and its final digit determine the unsigned block.
// The previous digit is the unique element of 0..9 equal to digit-E mod 10.
function recoverUnsigned(digit,E) {
  let value=0n,place=1n;
  while(E!==0n) {
    const previous=Number(((BigInt(digit)-E)%10n+10n)%10n);
    const jump=digit-previous;
    E=(E-BigInt(jump))/10n;
    value+=BigInt(Math.abs(jump))*place;
    place*=10n;
    digit=previous;
  }
  return {value,start:digit};
}
function testRecovery() {
  let checked=0;
  for(let digits=0;digits<10000;digits++) {
    const word=String(digits).padStart(4,"0");
    const ds=word.split("").map(Number);
    let E=0n,V=0n;
    for(let i=1;i<ds.length;i++) {
      const jump=ds[i]-ds[i-1];
      E=10n*E+BigInt(jump);
      V=10n*V+BigInt(Math.abs(jump));
    }
    const inverse=recoverUnsigned(ds[3],E);
    ensure(inverse.value===V && inverse.start===ds[0],"literal signed-word round trip");
    checked++;
  }
  return checked;
}
function testLargeRecoveredWord(digit,E,expected) {
  const {value,start}=expected;
  let current=digit,accumulator=E;
  // Read the independently rendered unsigned digits in reverse. The unique
  // preceding digit was determined by the signed residue at each stage.
  for(const symbol of String(value).split("").reverse()) {
    const prev=Number(((BigInt(current)-accumulator)%10n+10n)%10n);
    ensure(Math.abs(current-prev)===Number(symbol),"signed-to-unsigned digit");
    accumulator=(accumulator-BigInt(current-prev))/10n;
    current=prev;
  }
  ensure(accumulator===0n && current===start,"full recovered block");
}
function gcd(a,b) {
  while(b!==0n) [a,b]=[b,a%b];
  return a<0n?-a:a;
}
function fraction(n,d) {
  const g=gcd(n,d);
  return [n/g,d/g];
}
function offDecimal(d) {
  while(d%2n===0n)d/=2n;
  while(d%5n===0n)d/=5n;
  return d;
}
function lowerStates(terms,s1Min,s1Max) {
  const states=[];
  for(const {c:s0,q,r:r0} of terms) for(let s1=s1Min;s1<=s1Max;s1++){
    const V1=exactInteger(5*s1*(2*s0+1),"V1");
    for(const path of invertFirstBlock(V1,q)){
      const [n,d]=fraction(80n*BigInt(path.E),2n*BigInt(r0));
      if(n!==0n && offDecimal(d)===1n) states.push({s0,s1,r0,q:path.digit,n,d,core:offDecimal(2n*BigInt(r0)*d*d)});
    }
  }
  return states;
}
function invertBig(value,end) {
  let digits=[end],signed=[0n],place=1n;
  while(value && digits.length) {
    const x=Number(value%10n),prev=[],sums=[];
    value/=10n;
    for(let i=0;i<digits.length;i++){
      const digit=digits[i];
      if(digit>=x){prev.push(digit-x);sums.push(signed[i]+BigInt(x)*place);}
      if(x&&digit+x<=9){prev.push(digit+x);sums.push(signed[i]-BigInt(x)*place);}
    }
    place*=10n;
    digits=prev;
    signed=sums;
  }
  return digits.map((digit,i)=>({digit,E:signed[i]}));
}
function decimalPowerRatio(n,d) {
  if(n<0n)n=-n;
  if(n===0n)return false;
  while(n%10n===0n)n/=10n;
  while(d%10n===0n)d/=10n;
  return n===d;
}
function checkUpper(st,s2,s3,start,m,f,counts) {
  const {s0,s1,r0,n,d}=st;
  const b=BigInt(s2),a=BigInt(s1);
  const V4=5000n*(b*b+2n*a*s3),V5=100000n*b*s3,V6=500000n*s3*s3;
  for(const path of invertBig(V4,start)){
    counts.fourthBlock++;
    const rn=80n*path.E*f*f-m*m,rd=2n*BigInt(r0)*f*f;
    if(rn===0n)continue;
    let initialDigit;
    for(const [digit,unit] of [[2,4n],[5,2n],[8,8n]])
      if(decimalPowerRatio(rn,rd*unit)) initialDigit=digit;
    if(initialDigit===undefined)continue;
    counts.leadingPower++;
    const n5=n*rn,d5=40n*d*rd;
    if(n5%d5!==0n)continue;
    const first=recoverUnsigned(path.digit,n5/d5);
    if(first.value!==V5)continue;
    counts.fifthMatch++;
    const n6=m*rn,d6=40n*f*rd;
    if(n6%d6!==0n)continue;
    const top=recoverUnsigned(first.start,n6/d6);
    if(top.value!==V6||top.start!==initialDigit)continue;
    counts.identities.push({s0,s1,s2,s3:String(s3),r0,r1:[String(n),String(d)],
      r2:[String(m),String(f)],r4:[String(rn),String(rd)],initialDigit});
  }
}
function scan(terms,range1,range2) {
  const states=lowerStates(terms,...range1);
  const counts={terminal:terms.length,lowerStates:states.length,secondBlock:0,smoothSecond:0,
    signedThird:0,integralLeading:0,positiveLeading:0,fourthBlock:0,leadingPower:0,fifthMatch:0,identities:[]};
  for(const state of states) for(let s2=range2[0];s2<=range2[1];s2++) {
    const {s0,s1,r0,q,n,d}=state;
    const V2=exactInteger(50*(s1*s1+s2*(2*s0+1)),"V2");
    // For these published boxes the unsigned digit width gives an exact
    // safe-integer signed value during the bounded, backward decimal walk.
    ensure(String(V2).length<=14,"V2 signed word width");
    for(const path of invertFirstBlock(V2,q)) {
      counts.secondBlock++;
      const numer=80n*BigInt(path.E)*d*d-n*n,denom=2n*BigInt(r0)*d*d;
      if(numer===0n || numer%state.core!==0n)continue;
      const [m,f]=fraction(numer,denom);
      counts.smoothSecond++;
      const top=n*m,bottom=40n*d*f;
      if(top%bottom!==0n)continue;
      counts.signedThird++;
      const expectedSigned=top/bottom;
      const V3=recoverUnsigned(path.digit,expectedSigned);
      testLargeRecoveredWord(path.digit,expectedSigned,V3);
      const na=V3.value-1000n*BigInt(s1)*BigInt(s2),da=500n*BigInt(2*s0+1);
      if(na%da!==0n)continue;
      counts.integralLeading++;
      const s3=na/da;
      if(s3<=0n)continue;
      counts.positiveLeading++;
      checkUpper(state,s2,s3,V3.start,m,f,counts);
    }
  }
  return counts;
}
const small=scan(terminalStates(0,5),[1,2000],[1,500]);
const large=scan(terminalStates(2001,1000000),[1,100000],[1,100000]);
console.log(JSON.stringify({wordRoundTrips:testRecovery(),small,large},null,2));
