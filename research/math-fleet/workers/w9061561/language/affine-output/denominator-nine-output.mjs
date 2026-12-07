// node denominator-nine-output.mjs
// Values in each array are supplied from constant to leading coefficient.
function mod9(n) { return Number((n % 9n + 9n) % 9n); }
function value(coefficients, x) {
  return coefficients.reduceRight((n, coefficient) => n * x + coefficient, 0n);
}
function blocks(numerator) {
  const n = numerator.map((v, i) => v * 100n ** BigInt(i));
  const degree = n.length - 1;
  const residues = new Array(n.length);
  const offsets = new Array(n.length);
  let remainder = 0;
  for (let i = degree; i >= 0; i--) {
    const current = n[i] + BigInt(remainder);
    remainder = mod9(current);
    residues[i] = remainder;
    offsets[i] = (current - BigInt(remainder)) / 9n;
  }
  if (remainder !== 0) throw new RangeError("nonintegral specializations");
  let borrow = 0;
  const low = [];
  for (let i = 0; i < degree; i++) {
    let digit = residues[i + 1], offset = offsets[i] - BigInt(borrow);
    borrow = Number(digit === 0 && offset < 0n);
    if (borrow) { digit = 9; offset++; }
    let width = 1, power = 10n, ending;
    for (;;) {
      ending = BigInt(digit) * (power - 1n) / 9n + offset;
      if (ending >= 0n && ending < power) break;
      width++; power *= 10n;
    }
    low.push({digit, word: String(ending).padStart(width, "0")});
  }
  const high = offsets[degree] - BigInt(borrow);
  if (high <= 0n) throw new Error("the initial rescaling must leave a high digit");
  return {degree, high:String(high), low};
}
function* walks(start, text) {
  let current = [{last:start, word:""}];
  for (const letter of text) {
    const next = [];
    for (const {last, word} of current) {
      const n = Number(letter);
      for (const digit of new Set([last-n, last+n]))
        if (digit >= 0 && digit <= 9) next.push({last:digit, word:word + String(digit)});
    }
    current = next;
  }
  yield* current;
}
// Return 99 times theta, and preserve both actual gap end digits.
function gap(start, jump, lengthParity) {
  if (jump === 0) return {end:start, first:start, before:11*start, after:11*start};
  if (jump < 5) throw new RangeError("branching gap outside this test");
  const first = start + jump <= 9 ? start + jump : start - jump;
  if (first < 0) return null;
  const end = lengthParity ? first : start;
  return {end, first, before:10*first + start, after:end === start ? 10*first + start : 10*start + first};
}
function* paths(profile, parity) {
  const {degree, high, low} = profile;
  for (let c = 1; c <= 9; c++) for (const upper of walks(c, high)) {
    const A = 8n * BigInt(c) * 10n ** BigInt(high.length);
    const B = Array(degree+1).fill(0n);
    B[degree] = 99n * (72n*BigInt(upper.word)-A);
    B[0] += 99n*9n;
    const start = {last:upper.last, pieces:[], B};
    let partial = [start];
    for (let i = degree - 1; i >= 0; i--) {
      const next = [];
      const {digit, word} = low[i];
      for (const row of partial) {
        const turn = gap(row.last, digit, (parity - word.length % 2 + 2) % 2);
        if (!turn) continue;
        for (const lower of walks(turn.end, word)) {
          const coefficients = row.B.slice();
          coefficients[i+1] += 72n * BigInt(turn.before);
          coefficients[i] += 72n * (99n * BigInt(lower.word) - BigInt(turn.after)*10n**BigInt(word.length));
          const piece = {start:row.last, first:turn.first, word:lower.word};
          next.push({last:lower.last, pieces:row.pieces.concat([piece]), B:coefficients});
        }
      }
      partial = next;
    }
    for (const row of partial) yield {c, upper:upper.word, A, pieces:row.pieces, B:row.B};
  }
}
function literalOutput(n) {
  const digits = String(n);
  let word = "0";
  for (let i=1; i<digits.length; i++) word += Math.abs(Number(digits[i])-Number(digits[i-1]));
  return BigInt(word);
}
function materialize(profile, path, K, h) {
  let input = String(path.c).repeat(h) + path.upper;
  for (const [level, piece] of path.pieces.entries()) {
    const fixed = profile.low[profile.degree-1-level];
    for (let j=0; j<K-fixed.word.length; j++) input += j%2 ? piece.start : piece.first;
    input += piece.word;
  }
  return BigInt(input);
}
function ordinaryCount(word) {
  let counts = Array(10).fill(1n);
  counts[0]=0n;
  for (const ch of word) {
    const next = Array(10).fill(0n);
    for(let i=0;i<10;i++) for(let j=0;j<10;j++)
      if(Math.abs(i-j)===Number(ch)) next[j]+=counts[i];
    counts=next;
  }
  return counts.reduce((a,b)=>a+b,0n);
}
function triangularNumerator(polynomial) {
  // First substitute 10X to make P(10X)(P(10X)+3)/2 integral.
  const scaled = polynomial.map((v,i)=>v*10n**BigInt(i));
  const product = Array(2*scaled.length-1).fill(0n);
  for(let i=0;i<scaled.length;i++) {
    product[i]+=3n*scaled[i];
    for(let j=0;j<scaled.length;j++) product[i+j]+=scaled[i]*scaled[j];
  }
  return product.map(v=>v/2n);
}
function verify(condition, reason) { if (!condition) throw new Error(reason); }
const catalog = new Map();
function record(n) { catalog.set(n.map(String).join(","), n); }
for (let leading=1; leading<=11; leading++) for (let constant=-16; constant<=16; constant++)
  if ((leading+constant)%9===0) record([BigInt(constant),BigInt(leading)]);
for (let middle=-12; middle<=12; middle++) for (let high=1; high<=11; high++) {
  let constant=-(middle+high)%9;
  if ((middle+high)%2) constant+=9;
  record([BigInt(constant),BigInt(middle),BigInt(high)]);
}
for (const [a,b] of [[1,5],[4,5],[5,1],[8,1],[1,-4],[10,-13]]) {
  record(triangularNumerator([BigInt(b), BigInt(a)]));
  record(triangularNumerator([BigInt(b), 9n, BigInt(a)]));
  record(triangularNumerator([BigInt(b), -9n, BigInt(a)]));
}
let tested=0, pathCount=0, literalChecks=0, deadPhases=0, poleChecks=0;
const gapDigits=new Set();
const affineExample=[];
for (const numerator of catalog.values()) {
  const profile=blocks(numerator);
  const jumps=profile.low.map(block=>block.digit);
  if (jumps.some(d=>d>0 && d<5) || jumps.every(d=>d===0)) continue;
  tested++;
  const highest=jumps.findLastIndex(d=>d!==0);
  for(const p of jumps)gapDigits.add(p);
  for (let parity=0; parity<=1; parity++) {
    let K=1+Math.max(1,...profile.low.map(block=>block.word.length));
    K+=(parity-K%2+2)%2;
    const X=10n**BigInt(K), trueOutput=value(numerator,100n*X)/9n;
    let decimal=profile.high;
    for (const group of profile.low.slice().reverse())
      decimal+=String(group.digit).repeat(K-group.word.length)+group.word;
    verify(decimal===String(trueOutput),"stable decimal blocks");
    let npaths=0;
    for(const path of paths(profile,parity)) {
      npaths++;pathCount++;
      verify(path.B[highest+1]%11n!==0n,"highest forced-gap pole");
      verify((path.B[0]-99n)%8n===0n,"nonzero constant");
      poleChecks++;
      for(const h of [1,2,5]) {
        const input=materialize(profile,path,K,h);
        verify(literalOutput(input)===trueOutput,"decimal input");
        const square=99n*9n*(8n*input+1n);
        verify(square===99n*path.A*10n**BigInt(h)*X**BigInt(profile.degree)+value(path.B,X),"radicand");
        literalChecks++;
      }
    }
    verify(BigInt(npaths)===ordinaryCount(decimal),"independent ordinary preimage count");
    if (npaths===0) deadPhases++;
  }
}
for(let k=5;k<=14;k++) {
  const K=k-2,n=(10n**BigInt(k)+5n)/3n;
  const output=n*(n+1n)/2n;
  const word="5".repeat(K)+"627"+"7".repeat(K-2)+"80";
  verify(String(output)===word,"affine example output");
  const count=ordinaryCount(word);
  verify(count===BigInt(K%2===0?3:4),"affine example has unrestricted ordinary preimages");
  affineExample.push(Number(count));
}
console.log(JSON.stringify({testPolynomials:tested, pathCount, literalChecks, deadPhases, poleChecks,
  gapDigits:[...gapDigits].sort((a,b)=>a-b), affineExample},null,2));
