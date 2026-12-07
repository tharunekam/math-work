// A087597. Run: node cubic-leading-digits.mjs [positive integer leading coefficient]
// A gap of at least two is already required by the separate valuation theorem.
function digitsLowFirst(number, width) {
  return Array.from({length: width}, (_, index) => Math.floor(number / 10 ** index) % 10);
}
function walkAccepts(digits, modulus, target, startDigits, initialValue = 0) {
  let states = new Set(startDigits.map(digit => modulus * digit + initialValue));
  for (const difference of digits) {
    const nextStates = new Set();
    for (const code of states) {
      const before = Math.floor(code / modulus);
      const residue = code % modulus;
      for (const signedJump of new Set([difference, -difference])) {
        const after = before - signedJump;
        if (after >= 0 && after <= 9) {
          const nextResidue = (10 * residue + signedJump + 2 * modulus) % modulus;
          nextStates.add(modulus * after + nextResidue);
        }
      }
    }
    states = nextStates;
  }
  return [...states].some(state => state % modulus === target);
}
const allDigits = Array.from({length: 10}, (_, index) => index);
const rules = [
  {phase: 8, exponent: 0, boundary: 8, modulus: 8, target: 4},
  {phase: 400, exponent: 1, boundary: 2, modulus: 8, target: 4},
  {phase: 8000, exponent: 2, boundary: 8, modulus: 16, target: 8}
];
// Choose any common sign for the unseen higher terms. Every alteration there
// is twice a multiple of 1000; this vanishes modulo 8 and 16.
function passesSuffix(unit, rule) {
  const value = 8 * unit ** 2;
  const digits = digitsLowFirst(value, 3).reverse();
  const prefixResidue = Math.floor(value / 1000) % rule.modulus;
  return walkAccepts(digits, rule.modulus, rule.target, allDigits, prefixResidue);
}
// Independent implementation: enumerate three unsigned jump signs, then check
// that their cumulative heights fit in the ten possible input digit levels.
function signedSuffix(unit, rule) {
  const value = 8 * unit ** 2;
  const digits = digitsLowFirst(value, 3);
  for (let mask = 0; mask < 8; mask++) {
    let digit = 0;
    let min = 0;
    let max = 0;
    let signedValue = value - value % 1000;
    for (const [i, magnitude] of digits.entries()) {
      const jump = ((mask >> i) & 1) ? -magnitude : magnitude;
      digit += jump;
      min = Math.min(digit, min);
      max = Math.max(digit, max);
      signedValue += jump * 10 ** i;
    }
    if (max - min <= 9 && (signedValue - rule.target) % rule.modulus === 0) return true;
  }
  return false;
}
function normalizedLeading(input) {
  if (input <= 0n) throw new RangeError("Expected a positive leading coefficient");
  let atFive = 0, atTwo = 0;
  for (let n = input; n % 5n === 0n; n /= 5n) atFive++;
  for (let n = input; n % 2n === 0n; n /= 2n) atTwo++;
  if (atTwo - atFive < 2) return null;
  const rule = rules[atFive % 3];
  const unit = input / (4n * 10n ** BigInt(atFive));
  if (rule.phase === 8000 && unit % 2n) return null;
  return {rule, unit};
}
function acceptsFullWord(unit, rule) {
  const digits = (8n * unit * unit).toString().split("").map(Number);
  return walkAccepts(digits, rule.modulus, rule.target, [rule.boundary]);
}
function literalFull(digits, rule, position = 0, before = rule.boundary, signed = 0n) {
  if (position === digits.length) return (signed - BigInt(rule.target)) % BigInt(rule.modulus) === 0n;
  const magnitude = digits[position];
  for (const after of new Set([before - magnitude, before + magnitude])) {
    if (after >= 0 && after <= 9 && literalFull(digits, rule, position+1, after, 10n*signed+BigInt(before-after))) return true;
  }
  return false;
}
function check(condition) { if (!condition) throw new Error("regression mismatch"); }
const results = [];
for (const rule of rules) {
  const accepted = [];
  let suffixComparisons = 0, fullComparisons = 0;
  for (let unit = 1; unit < 1000; unit++) {
    if (unit % 5 === 0 || (rule.phase === 8000 && unit % 2 !== 0)) continue;
    const literal = signedSuffix(unit, rule);
    const status = passesSuffix(unit, rule);
    check(literal === status);
    // Use an even representative in the phase where the primitive value is even.
    const representative = rule.phase === 8000 && (unit % 125) % 2 ? unit % 125 + 125 : unit % 125;
    check(status === passesSuffix(representative, rule));
    suffixComparisons++;
    if (unit <= 500) {
      const full = acceptsFullWord(BigInt(unit), rule);
      const digits = String(8*unit*unit).split("").map(Number);
      check(full === literalFull(digits, rule));
      if (digits.length >= 3) check(!full || status);
      fullComparisons++;
    }
  }
  for (let residue = 1; residue < 125; residue++) {
    if (residue % 5 === 0) continue;
    const unit = rule.phase === 8000 && residue % 2 ? residue + 125 : residue;
    if (passesSuffix(unit, rule)) accepted.push(residue);
  }
  results.push({phase:rule.phase, accepted, suffixComparisons, fullComparisons});
}
if (process.argv.length > 2) {
  const leading = BigInt(process.argv[2]);
  const normalized = normalizedLeading(leading);
  const passes = normalized !== null && acceptsFullWord(normalized.unit, normalized.rule);
  console.log(JSON.stringify({leading:String(leading), phase:normalized?.rule.phase ?? null, passes}));
} else console.log(JSON.stringify(results));