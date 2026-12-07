// node rational-output-leading.mjs [maximum nonterminating denominator]
function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function step(mask,digit) {
  return ((mask << digit) | (mask >> digit)) & 1023;
}
function explicitImpossible(word) {
  for(let i=0;i<word.length;i++) {
    const middle=word[(i+1)%word.length];
    if(word[i]===9 && middle>=1 && middle<=8 && word[(i+2)%word.length]===9) return i;
  }
  return -1;
}
// Independent DFA using ordinary sets and actual pairwise absolute differences.
function literalReach(digits) {
  let states = new Set([0,1,2,3,4,5,6,7,8,9]);
  for(const difference of digits) {
    const next=new Set();
    for(const before of states) for(let after=0; after<=9; after++)
      if(Math.abs(before-after)===difference) next.add(after);
    states=next;
    if(!states.size) break;
  }
  return states;
}
function classify(word) {
  const forbidden=explicitImpossible(word);
  if(forbidden>=0) {
    const certificate=[0,1,2].map(j=>word[(forbidden+j)%word.length]);
    if(literalReach(certificate).size) throw new Error("invalid forbidden triple");
    return "triple";
  }
  let mask=1023;
  const prefix=[];
  for(let copy=0;copy<10;copy++) {
    for(const digit of word) {
      prefix.push(digit);
      mask=step(mask,digit);
      if(!mask) {
        if(literalReach(prefix).size) throw new Error("independent rejection mismatch");
        return "prefix";
      }
    }
  }
  if(!literalReach(prefix).size) throw new Error("independent survival mismatch");
  return "cyclic";
}
function denominator(q) {
  const modulus=q*q, seen=new Uint8Array(modulus);
  let unitCount=0, coverage=0, triple=0, prefix=0;
  const viable=[];
  for(let first=1;first<modulus;first++) {
    if(seen[first] || gcd(first,q)!==1) continue;
    const digits=[];
    let remainder=first;
    do {
      if(seen[remainder]) throw new Error("overlapping orbits");
      seen[remainder]=1;
      const product=10*remainder;
      digits.push(Math.floor(product/modulus));
      remainder=product%modulus;
    } while(remainder!==first);
    coverage+=digits.length;
    const kind=classify(digits);
    if(kind==="cyclic") viable.push(first);
    else if(kind==="triple") triple++;
    else prefix++;
  }
  for(let i=1;i<=q;i++) if(gcd(i,q)===1) unitCount++;
  if(coverage!==q*unitCount) throw new Error("incomplete orbit coverage");
  return {q, triple, prefix, viable};
}
const maximum=Number(process.argv[2]??1000);
if(!Number.isInteger(maximum)||maximum<2||maximum>1000) throw new RangeError("support 2 through 1000");
const summary={maximum,denominators:0,orbits:0,explicitTriples:0,otherDead:0,viable:[]};
for(let q=2;q<=maximum;q++) {
  if(gcd(q,10)!==1) continue;
  const item=denominator(q);
  summary.denominators++;
  summary.orbits+=item.triple+item.prefix+item.viable.length;
  summary.explicitTriples+=item.triple;
  summary.otherDead+=item.prefix;
  if(item.viable.length) summary.viable.push({q,orbitRepresentatives:item.viable});
}
console.log(JSON.stringify(summary,null,2));
