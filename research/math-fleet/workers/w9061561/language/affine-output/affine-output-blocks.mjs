// Exact block identities for the OEIS A087597 output indices a*10^k+b.
// Run with Node: node affine-output-blocks.mjs
// Each variable K below is k-1. Word widths refer to differences,
// so the emitted input suffix does not include its initial digit.
function requireEqual(actual, expected, context) {
  if (actual !== expected) throw new Error(context + ": " + actual + " != " + expected);
}
function decimalWalk(word, start) {
  let paths = [{ end: start, word: "" }];
  for (const symbol of word) {
    const difference = Number(symbol);
    const nextPaths = [];
    for (const path of paths) {
      for (const digit of difference === 0 ? [path.end] : [path.end-difference, path.end+difference]) {
        if (0 <= digit && digit <= 9) {
          nextPaths.push({ end: digit, word: path.word + String(digit) });
        }
      }
    }
    paths = nextPaths;
  }
  return paths;
}
function triangle(n) {
  return n * (n + 1n) / 2n;
}
function differenceWord(m) {
  const digits = String(m);
  let output = "";
  for (let i = 1; i < digits.length; i++) {
    output += Math.abs(Number(digits[i]) - Number(digits[i-1]));
  }
  return BigInt(output || "0");
}
function decimalPower(n) {
  return 10n ** BigInt(n);
}
function describe(a, b) {
  a = BigInt(a);
  b = BigInt(b);
  const negative = b < 0n;
  const high = 50n*a*a - (negative ? 1n : 0n);
  const v = 5n*a*(negative ? -2n*b-1n : 2n*b+1n);
  const width = String(v).length;
  const middle = negative ? String(decimalPower(width)-v).padStart(width, "0") : String(v);
  return { negative, high: String(high), middle, low: String(triangle(b)) };
}
function alternatingWord(start, length) {
  const pair = start === 0 ? "90" : "09";
  return pair.repeat(Math.ceil(length/2)).slice(0,length);
}
function checkTerminalValuations(n) {
  const digits = String(n), p = Number(digits[digits.length-1]);
  let i = digits.length-1;
  while (i>=0 && Number(digits[i])===p) i--;
  if (i<0) return false;
  const difference = p-Number(digits[i]), t = digits.length-1-i;
  const sign = difference>0 ? 1n : -1n;
  const S = 9n*n+BigInt(p), scaled = 10n*differenceWord(n);
  requireEqual((S-sign*scaled)%decimalPower(t+1),0n,"terminal unit digit");
  const prime = difference%2===0 ? 5n : 2n;
  const place = prime**BigInt(t);
  requireEqual(S%place,0n,"terminal valuation divides first expression");
  requireEqual(scaled%place,0n,"terminal valuation divides second expression");
  if ((S/place)%prime===0n || (scaled/place)%prime===0n) throw new Error("terminal valuation not exact");
  return true;
}
function verifyTerminalRange() {
  let nonconstant=0;
  for (let n=1n;n<=100000n;n++) if (checkTerminalValuations(n)) nonconstant++;
  return { range:[1,100000], verified:nonconstant };
}
function verifyLiteralCases() {
  let models = 0, checked = 0, emptyCases = 0, positiveHeads = 0;
  const counts = { nonnegative: 0, negative: 0, lowZero: 0, complementLeadingZero: 0 };
  for (let a = 1; a <= 12; a++) {
    for (let b = -12; b <= 12; b++) {
      const spec = describe(a,b);
      const { high, middle, low, negative } = spec;
      for (let phase = 1; phase <= 2; phase++) {
        const K = Math.max(middle.length,low.length) + phase;
        const X = decimalPower(K);
        const target = triangle(BigInt(a)*10n*X+BigInt(b));
        const firstGap = K-middle.length, secondGap = K-low.length;
        const delta = high + (negative ? "9" : "0").repeat(firstGap) + middle +
          "0".repeat(secondGap) + low;
        requireEqual(String(target),delta,"canonical output and block string");
        const suffixes = new Set(), independent = new Set();
        for (let c = 1; c <= 9; c++) {
          for (const emitted of decimalWalk(String(target),c)) {
            independent.add(String(c)+emitted.word);
          }
          for (const first of decimalWalk(high,c)) {
            const p = first.end, H = BigInt(first.word);
            if (negative && p !== 0 && p !== 9) continue;
            const pad = negative ? alternatingWord(p,firstGap) : String(p).repeat(firstGap);
            const shifted = Number(pad[pad.length-1]);
            for (const second of decimalWalk(middle,shifted)) {
              const q = second.end, F = BigInt(second.word);
              for (const last of decimalWalk(low,q)) {
                const G = BigInt(last.word), C = BigInt(c);
                const A = 8n*C*decimalPower(high.length);
                const B0 = 9n+72n*G-8n*BigInt(q)*decimalPower(low.length);
                // Store all coefficients with a denominator of 11.
                const initial = negative ? 72n*BigInt(p===0?10:1) : 88n*BigInt(p);
                const final = negative ? 72n*BigInt(shifted===0?10:1) : 88n*BigInt(p);
                const B2times11 = 11n*(72n*H-A)+initial;
                const B1times11 = 11n*(72n*F+8n*BigInt(q))-final*decimalPower(middle.length);
                requireEqual((B0%8n+8n)%8n,1n,"nonzero constant");
                if (B1times11===0n) throw new Error("nonzero middle coefficient");
                if (negative && (B1times11%11n===0n || B2times11%11n===0n)) {
                  throw new Error("11-adic valuation");
                }
                const tail = first.word + pad + second.word + String(q).repeat(secondGap) + last.word;
                suffixes.add(String(c)+tail);
                for (const h of [1,2,6]) {
                  const m = BigInt(String(c).repeat(h)+tail);
                  requireEqual(differenceWord(m),target,"direct digit differences");
                  const model = 11n*A*decimalPower(h)*X*X+B2times11*X*X+B1times11*X+11n*B0;
                  requireEqual(model,99n*(8n*m+1n),"exact scaled triangular radicand");
                  if (!negative) {
                    const N = BigInt(String(c).repeat(h)+first.word);
                    const S = 9n*N+BigInt(p);
                    requireEqual(differenceWord(N),BigInt(high),"leading output 50 times a square");
                    requireEqual(11n*A*decimalPower(h)+B2times11,88n*S,"positive leading coefficient");
                    requireEqual(checkTerminalValuations(N),true,"nonconstant head");
                    if (squareRootIfExact(8n*S)!==null) throw new Error("unexpected positive leading square");
                    positiveHeads++;
                  }
                  checked++;
                }
                models++;
                counts[negative?"negative":"nonnegative"]++;
                if (low==="0") counts.lowZero++;
                if (negative && middle.startsWith("0")) counts.complementLeadingZero++;
              }
            }
          }
        }
        requireEqual(suffixes.size,independent.size,"inverse path count");
        for (const word of independent) {
          if (!suffixes.has(word)) throw new Error("missing inverse path");
        }
        if (independent.size===0) emptyCases++;
      }
    }
  }
  return { a: [1,12], b: [-12,12], cases: 600, models, checked, positiveHeads, emptyCases, counts };
}
function powerOfTenRatio(numerator,denominator) {
  if (numerator<=0n) return null;
  let exponent = 0;
  while (numerator%10n===0n) { numerator/=10n; exponent++; }
  while (denominator%10n===0n) { denominator/=10n; exponent--; }
  return numerator===denominator ? exponent : null;
}
function squareRootIfExact(n) {
  if (n<0n) return null;
  if (n<2n) return n;
  let upper = 1n << BigInt(Math.ceil(n.toString(2).length/2));
  for (;;) {
    const lower = (upper+n/upper)/2n;
    if (lower>=upper) return upper*upper===n ? upper : null;
    upper=lower;
  }
}
function auditNonnegativeGrid(limitA,limitB) {
  const terminalOffsets = [], identities = [];
  const leadingCache = new Map(), middleCache = new Map();
  let terminalPaths = 0, tested = 0;
  for (let b = 0; b <= limitB; b++) {
    const low = String(triangle(BigInt(b))), lowScale = decimalPower(low.length);
    const terminal = Array.from({length:10},(_,q)=>{
      const available=[];
      for (const last of decimalWalk(low,q)) {
        const B0 = 9n+72n*BigInt(last.word)-8n*BigInt(q)*lowScale;
        if (squareRootIfExact(B0)!==null) { available.push(B0); terminalPaths++; }
      }
      return available;
    });
    if (terminal.every(paths=>paths.length===0)) continue;
    terminalOffsets.push(b);
    for (let a = 1; a <= limitA; a++) {
      let leading = leadingCache.get(a);
      if (leading===undefined) {
        leading=[];
        const high=String(50n*BigInt(a)**2n), scale=decimalPower(high.length);
        for (let c=1;c<=9;c++) {
          for (const first of decimalWalk(high,c)) {
            const A=8n*BigInt(c)*scale;
            leading.push({p:first.end,A,B2:72n*BigInt(first.word)+8n*BigInt(first.end)-A});
          }
        }
        leadingCache.set(a,leading);
      }
      if (!leading.length) continue;
      const mid=String(5n*BigInt(a)*(2n*BigInt(b)+1n));
      let middle = middleCache.get(mid);
      if (middle===undefined) {
        const scale=decimalPower(mid.length);
        middle=Array.from({length:10},(_,p)=>decimalWalk(mid,p).map(second=>({
          q:second.end, B1:72n*BigInt(second.word)-8n*BigInt(p)*scale+8n*BigInt(second.end)
        })));
        if (middleCache.size<10000) middleCache.set(mid,middle);
      }
      for (const {p,A,B2} of leading) for (const {q,B1} of middle[p]) {
        if (B1===0n) throw new Error("zero middle coefficient");
        for (const B0 of terminal[q]) {
          tested++;
          const h=powerOfTenRatio(B1*B1-4n*B0*B2,4n*B0*A);
          if (h!==null && h>=1) identities.push({a,b,h});
        }
      }
    }
  }
  return { a:[1,limitA], b:[0,limitB], terminalOffsets, terminalPaths, tested, identities };
}
const result = { terminal:verifyTerminalRange(), direct:verifyLiteralCases(), nonnegative:auditNonnegativeGrid(4000,6000) };
console.log(JSON.stringify(result,null,2));
