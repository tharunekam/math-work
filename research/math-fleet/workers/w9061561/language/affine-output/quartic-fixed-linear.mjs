// Exact-integer replay of the fixed linear coefficient quartic search.
// Port of the December 4 fixed-linear reconstruction (math-work commit 895a955a,
// fresh-positive/quartic_linear_reconstruct.py). Its archived exact counts at
// 6001..6200 and 6201..7000 were independently reproduced before extension.
// Usage: node quartic-fixed-linear.mjs [first last]
// The two arguments are inclusive magnitudes. Both coefficient signs are tested.
function mod(value, modulus) {
  const residue = value % modulus;
  return residue < 0n ? residue + modulus : residue;
}
function integerSquareRoot(n) {
  if (n < 2n) return n;
  let upper = 1n << BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) {
    const lower = (upper + n/upper)/2n;
    if (lower >= upper) return upper;
    upper = lower;
  }
}
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function inverseMod(a,modulus) {
  let r=modulus, next=a, coefficient=0n, nextCoefficient=1n;
  while (next) {
    const quotient=r/next;
    [r,next]=[next,r-quotient*next];
    [coefficient,nextCoefficient]=[nextCoefficient,coefficient-quotient*nextCoefficient];
  }
  return mod(coefficient,modulus);
}
function divisors(n) {
  const upper=integerSquareRoot(n), pairs=[];
  for(let divisor=1n;divisor<=upper;divisor++){
    if(n%divisor!==0n) continue;
    pairs.push(divisor);
    if(n/divisor!==divisor) pairs.push(n/divisor);
  }
  return pairs;
}
// This archived convention reads jumps from the lower end toward the higher
// end. Its signs are opposite to those in the low-terminal search.
function readSigned(value,digit) {
  let unsigned=0n, place=1n;
  while(value) {
    const next=Number(mod(BigInt(digit)+value,10n));
    const jump=next-digit;
    value=(value-BigInt(jump))/10n;
    unsigned+=place*BigInt(Math.abs(jump));
    digit=next;
    place*=10n;
  }
  return {unsigned,digit};
}
function canMove(word,start,end) {
  let digits=1<<start;
  while(word && digits) {
    const difference=Number(word%10n);
    word/=10n;
    digits=((digits<<difference)|(digits>>difference))&1023;
  }
  return (digits&(1<<end))!==0;
}
function makeWalkCache() {
  const cache=new Map();
  return function signedWalks(word,start) {
    const key=String(word)+":"+start;
    if(cache.has(key)) return cache.get(key);
    let states=[{digit:start,signed:0n}],place=1n;
    while(word) {
      const d=Number(word%10n);
      word/=10n;
      if(d) {
        const next=[];
        for(const {digit,signed} of states) {
          if(digit>=d) next.push({digit:digit-d,signed:signed-BigInt(d)*place});
          if(digit+d<=9) next.push({digit:digit+d,signed:signed+BigInt(d)*place});
        }
        states=next;
      }
      place*=10n;
    }
    if(cache.size>=16384) cache.clear();
    cache.set(key,states);
    return states;
  };
}
function checkTerminal(r0,r1,r2,r4,s0,s1,s2,s3,d2,counts) {
  const base=(9n-r0*r0)/8n, units=Number(mod(base,10n));
  const low=readSigned(base-BigInt(units),units);
  if(low.unsigned!==5n*s0*(s0+1n)) return;
  counts.terminal++;
  const one=readSigned(-r0*r1/4n,low.digit);
  if(one.unsigned!==5n*(2n*s0+1n)*s1) return;
  const two=readSigned(-(r1*r1+2n*r0*r2)/8n,one.digit);
  if(two.unsigned!==5n*(s1*s1+(2n*s0+1n)*s2) || two.digit!==d2) return;
  if((r0+r1+r2+r4)%3n!==0n) return;
  counts.identities.push({R:[r0,r1,r2,0n,r4].map(String),S:[s0,s1,s2,s3].map(String),units});
}
function checkMiddle(r1,r2,r4,s2,s3,d4,sizeLimit,walks,counts) {
  const absR4=r4<0n?-r4:r4;
  for(let d2=0;d2<=9;d2++){
    const three=readSigned(-r1*r2/4n,d2);
    let value=three.unsigned-5n*s3;
    if(value<=0n||value%10n!==0n) continue;
    value/=10n;
    const common=gcd(s2,s3);
    if(value%common!==0n) continue;
    const modulus=s3/common;
    const first=modulus>1n?mod((value/common)*inverseMod(s2/common,modulus),modulus):0n;
    const upper=value/s2<sizeLimit?value/s2:sizeLimit;
    for(let s1=first||modulus;s1<=upper;s1+=modulus){
      if(mod(s1-r1/4n,2n)!==0n) continue;
      const s0=(value-s1*s2)/s3, y0=2n*s0+1n;
      const B4=5n*(s2*s2+2n*s1*s3);
      const bound=integerSquareRoot(10n*y0*y0-1n);
      const margin=2n*bound*absR4;
      if(r2*r2-margin>8n*B4 || 8n*B4>19n*(r2*r2+margin)) continue;
      if(!canMove(B4,three.digit,d4)) continue;
      counts.central++;
      for(const four of walks(B4,three.digit)){
        if(four.digit!==d4) continue;
        const numerator=-8n*four.signed-r2*r2,denominator=2n*r4;
        if(numerator%denominator!==0n) continue;
        const r0=numerator/denominator;
        if(r0<=0n||r0>bound||r0%2n!==1n) continue;
        counts.odd++;
        checkTerminal(r0,r1,r2,r4,s0,s1,s2,s3,d2,counts);
      }
    }
  }
}
function testLeading(r1,r4,top,walks,counts) {
  const limit=integerSquareRoot(3610n*r1*r1)/20n;
  for(let d4=0;d4<=9;d4++){
    const five=readSigned(-r1*r4/4n,d4);
    if(five.unsigned%10n!==0n) continue;
    const product=five.unsigned/10n;
    for(const s3 of divisors(product)){
      const s2=product/s3;
      if(s3%2n!==0n||mod(s2-r4/4n,2n)!==0n) continue;
      const B6=5n*s3*s3;
      if(!canMove(B6,five.digit,top)) continue;
      for(const six of walks(B6,five.digit)){
        if(six.digit!==top||(-4n*six.signed)%r4!==0n) continue;
        const r2=-4n*six.signed/r4;
        if(r2%20n!==0n||mod(r1/4n+s2-r2/4n,2n)!==0n) continue;
        counts.high++;
        if(s3>counts.largest) counts.largest=s3;
        checkMiddle(r1,r2,r4,s2,s3,d4,limit,walks,counts);
      }
    }
  }
}
function run(first,last) {
  const counts={high:0,central:0,odd:0,terminal:0,largest:0n,identities:[]};
  const walks=makeWalkCache();
  for(let m=20*Math.ceil(first/20);m<=last;m+=20){
    for(const r1 of [BigInt(m),-BigInt(m)])
      for(const [top,unit] of [[2,4n],[5,2n],[8,8n]])
        for(let j=0;j<4;j++){
          const magnitude=unit*10n**BigInt(j);
          if(magnitude%4n===0n)
            for(const r4 of [magnitude,-magnitude]) testLeading(r1,r4,top,walks,counts);
        }
  }
  return {first,last,...counts,largest:String(counts.largest)};
}
const args=typeof process!=="undefined"?process.argv.slice(2):[];
const first=args.length?Number(args[0]):100001;
const last=args.length?Number(args[1]):110000;
if(!Number.isSafeInteger(first)||!Number.isSafeInteger(last)||first<1||last<first)
  throw new Error("expected two positive ordered inclusive bounds");
console.log(JSON.stringify(run(first,last),null,2));
