"use strict";

const {highPaths, inverseWord, forwardWord} = require("./quartic-phase-400.cjs");
const {liftTerminal} = require("./quartic-terminal-range.cjs");

const maxRoot = 94000000;
const priorLimit = 10000000;
const crossCheck = process.argv.includes("--cross-check");
const fiveDivisible = process.argv.includes("--five-roots");

function assert(test, message) {
  if (!test) throw new Error(message);
}

function mod10(a) {
  return ((a % 10) + 10) % 10;
}

// In this second decoder the signed integer is read one *ordinary magnitude
// digit* at a time. Its carry records the signed excess at previous places.
function independentWord(r) {
  const R = BigInt(r), t = (9n-R*R)/8n;
  const lower = Number((t%10n+10n)%10n);
  const e = (t-BigInt(lower))/10n, sign = e<0n ? -1 : 1;
  const magnitude = (e<0n ? -e : e).toString();
  let d = lower, carry = 0;
  const digits = [];
  for (let i=magnitude.length-1; i>=0 || carry; --i) {
    const a = i>=0 ? sign*(magnitude.charCodeAt(i)-48) : 0;
    const raw = d+a+carry, upper = mod10(raw);
    digits.push(Math.abs(upper-d));
    carry = (raw-upper)/10;
    d=upper;
  }
  return {digit:d, unsigned:BigInt(digits.reverse().join("") || "0")};
}

const squareMod = 11*13*17*19;
const squares = new Uint8Array(squareMod);
for (let n=0; n<squareMod; ++n) squares[(n*n)%squareMod]=1;

// The initial approximation is corrected and checked with arbitrary precision.
function triangularIndex(unsigned) {
  if (!squares[(8*(unsigned%squareMod)+1)%squareMod]) return null;
  const n=8n*BigInt(unsigned)+1n;
  let r=BigInt(Math.floor(Math.sqrt(Number(n))));
  while ((r+1n)*(r+1n)<=n) ++r;
  while (r*r>n) --r;
  if (r*r!==n) return null;
  assert(r%2n===1n,"triangular square root is even");
  return Number((r-1n)/2n);
}

function remainingRoots() {
  const cutoff=priorLimit*(priorLimit+1)/2, rows=[], caches=new Map();
  let tested=0;
  assert(Number.isSafeInteger(maxRoot*maxRoot), "root square bound exceeds safe range");
  for (let r=1; r<=maxRoot; r+=2) {
    if (fiveDivisible ? r%5!==0 : (r%5!==1 && r%5!==4)) continue;
    const t=(9-r*r)/8, lower=mod10(t), signed=(t-lower)/10;
    const word=forwardWord(signed,lower);
    ++tested;
    if (crossCheck) {
      const opposite=independentWord(r);
      assert(opposite.digit===word.digit && opposite.unsigned===BigInt(word.unsigned),
        "independent signed-word decoder disagreed at root "+r);
    }
    if (word.unsigned<=cutoff) continue;
    const s=triangularIndex(word.unsigned);
    if (s===null) continue;
    assert(inverseWord(word.unsigned,word.digit).some(
      end=>end.digit===lower && end.signed===signed), "unsigned inverse failed");
    const terminal={s,r,digit:word.digit};
    if (fiveDivisible) {
      rows.push(terminal);
    } else {
      const row=liftTerminal(terminal,caches);
      assert(row.counts.at(-1)===0,"surviving root in decimal lift");
      rows.push(row);
    }
  }
  return {tested,rows};
}

function rootCap(C) {
  const top=highPaths(C);
  let group5=0, cap=0n, attaining=null;
  for (const {sign,z,digit} of top) {
    for (let B=1; B<=41*Math.abs(z); B+=2) {
      for (const high of inverseWord(4*B*C,digit)) {
        if (high.signed%4!==0) continue;
        const U=-sign*high.signed/4;
        assert(U!==0,"zero middle input coefficient");
        ++group5;
        let largest=0, lower=0;
        for (let d=0; d<10; ++d) {
          const value=forwardWord(-4*U*z,d).unsigned;
          if (value%2===0 && value>largest) {
            largest=value;
            lower=d;
          }
        }
        // 4BCr|U| <= 4ABYC <= (AB+YC)^2 = (largest/2)^2.
        const n=BigInt(largest), bound=n*n/(16n*BigInt(B)*BigInt(C)*BigInt(Math.abs(U)));
        if (bound>cap) {
          cap=bound;
          attaining={z,B,U,lower,unsigned:largest};
        }
      }
    }
  }
  assert(cap <= BigInt(maxRoot),"the root census does not cover a coefficient bound");
  return {C,topPaths:top.length,group5,cap:Number(cap),attaining};
}

const {tested,rows}=remainingRoots();
if (fiveDivisible) {
  assert(rows.length===0,"a new terminal root for magnitude 8 or 8000 was found");
  const bound=BigInt(maxRoot+1)**2n;
  let low=0n, high=BigInt(maxRoot);
  while (low+1n<high) {
    const mid=(low+high)/2n;
    if (10n*(2n*mid+1n)**2n-1n<bound) low=mid;
    else high=mid;
  }
  console.log(JSON.stringify({priorTerminalLimit:priorLimit,maxPositiveRoot:maxRoot,
    oddRootsDivisibleByFive:tested,independentDigitCarryCheck:crossCheck,
    abovePriorTerminalLimit:rows,largestExcludedCubicConstant:Number(low),
    squareBound:(10n*(2n*low+1n)**2n-1n).toString(),
    nextEligibleRootSquare:bound.toString(),
    nextConstantSquareBound:(10n*(2n*high+1n)**2n-1n).toString()},null,2));
} else {
  const coefficients=[12,13,17,18,22].map(rootCap);
  console.log(JSON.stringify({priorTerminalLimit:priorLimit,maxPositiveRoot:maxRoot,
    oddRootsInResiduesOneAndFour:tested,independentDigitCarryCheck:crossCheck,
    abovePriorTerminalLimit:rows,coefficients},null,2));
}
