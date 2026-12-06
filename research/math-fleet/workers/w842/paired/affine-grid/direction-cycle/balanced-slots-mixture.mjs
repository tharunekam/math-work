import { createHash } from "node:crypto";

function gcd(a,b) {
  while (b!==0n) [a,b]=[b,a%b];
  return a;
}

function triangular(n) {
  return n*(n-1n)/2n;
}

function falling(n,r) {
  let value=1n;
  for (let j=0n; j<r; j++) value*=n-j;
  return value;
}

function exactQuotient(n,d) {
  if (n%d!==0n) throw new Error("expected an integer quotient");
  return n/d;
}

// Numerators of the full Bin(n,P/Q) probability distribution, in ascending
// order. Its common denominator is Q^n.
function binomialMass(n,P,Q) {
  const R=Q-P;
  if (P<=0n || R<=0n) throw new Error("probability outside (0,1)");
  const values=[R**BigInt(n)];
  for (let i=0; i<n; i++) {
    values.push(exactQuotient(values[i]*BigInt(n-i)*P,BigInt(i+1)*R));
  }
  if (values.reduce((a,b)=>a+b,0n)!==Q**BigInt(n)) throw new Error("unnormalized mass");
  return values;
}

function ceilDiv(n,d) {
  return (n+d-1n)/d;
}

export function mixture512(S) {
  if (!Number.isSafeInteger(S)||S<58) throw new Error("invalid S");
  const s=BigInt(S), r=BigInt(Math.ceil(S/2));
  const threshold=512n*(triangular(s-2n)+3n);
  let q=60;
  while (triangular(4n*BigInt(q+1)-1n)+2n<threshold) q++;
  if (triangular(4n*BigInt(q)-1n)+2n>=threshold) throw new Error("invalid q");
  const count=BigInt(q), M=6n*count+60n;
  const numerator=15625n*s, denominator=102024n*(4n*count-s);
  const g=gcd(numerator,denominator), P=numerator/g, Q=denominator/g;
  const six=binomialMass(q-60,P,Q), seven=binomialMass(60,P,Q);

  // I and J are independent. Their occupied slots total 6I+7J. Choose
  // r different slots in order and then average over the complete joint law.
  const slots=Array(Number(M)+1).fill(0n);
  for (let i=0; i<six.length; i++) {
    for (let j=0; j<seven.length; j++) slots[6*i+7*j]+=six[i]*seven[j];
  }
  let momentNumerator=0n;
  for (let k=Number(r); k<slots.length; k++) {
    if (slots[k]) momentNumerator+=slots[k]*falling(BigInt(k),r);
  }
  const H=exactQuotient(momentNumerator,Q**(count-r));
  const digits=H.toString();
  const normalizer=Q**r*falling(M,r);
  const power=Q**s*H**4n;
  const divisor=P**s*normalizer**4n;
  const chooseMR=exactQuotient(falling(M,r),falling(r,r));
  const factor=1_000_000n;
  return {S,r:Number(r),q,M:Number(M),P:String(P),Q:String(Q),digits:digits.length,
    coefficientSHA256:createHash("sha256").update(digits).digest("hex"),
    exactChooseCeilingPPM:Number(ceilDiv(factor*chooseMR*power,divisor)),
    powerUpperCeilingPPM:Number(ceilDiv(factor*M**r*power,falling(r,r)*divisor))};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  console.log(JSON.stringify([58,73,128,257,512].map(mixture512),null,2));
}
