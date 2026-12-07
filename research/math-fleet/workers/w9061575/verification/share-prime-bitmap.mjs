import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";

function sharePrimeBitmap(source) {
  const parse = (pattern, name) => {
    const entries = [...source.matchAll(pattern)];
    if (entries.length !== 1) throw Error("Expected one " + name + " literal");
    return entries[0];
  };
  const composite = parse(/^def compositeBits : ℕ := (0x[0-9a-f]+)$/gm, "composite");
  const prime = parse(/^def bits : ℕ := (0x[0-9a-f]+)$/gm, "prime");
  const bound = 200000;
  if (!source.includes("def primeBits : ℕ := (2^200001-1) ^^^ (compositeBits ||| 3)") ||
      !source.includes("private theorem bitmap : mask rows % (2^200001) = compositeBits := by decide +kernel") ||
      composite.index > prime.index || source.includes("certifiedPrimeBits")) {
    throw Error("Unrecognized prime bitmap layout");
  }
  const pc = BigInt(prime[1]), cc = BigInt(composite[1]);
  const interval = (1n << BigInt(bound + 1)) - 4n;
  if ((pc ^ cc) !== interval || (pc & cc) !== 0n) throw Error("Bitmaps do not partition [2, 200000]");
  const hex = prime[1].slice(2);
  const bitmap = new Uint8Array(Math.ceil(hex.length / 2));
  for (let i = 0; i < bitmap.length; i++) {
    const end = hex.length - 2*i;
    bitmap[i] = Number.parseInt(hex.slice(Math.max(0, end - 2), end), 16);
  }
  const sieve = new Uint8Array(bound + 1);
  sieve.fill(1, 2);
  for (let p = 2; p * p <= bound; p++) {
    if (sieve[p]) for (let m = p * p; m <= bound; m += p) sieve[m] = 0;
  }
  let count = 0;
  for (let n = 0; n <= bound; n++) {
    if ((bitmap[n >> 3] >> (n & 7) & 1) !== sieve[n]) throw Error("Prime bitmap bit " + n);
    count += sieve[n];
  }
  const output = source.replace(composite[0], "def certifiedPrimeBits : ℕ := " + prime[1] + "\n" +
    "def compositeBits : ℕ := (2^200001 - 4) ^^^ certifiedPrimeBits").replace(
    prime[0], "def bits : ℕ := BitSieve.certifiedPrimeBits");
  return {output, count, bitsChecked: bound + 1, compositeDigitsRemoved: composite[1].length-2};
}

const [input, output] = process.argv.slice(2);
if (!input || !output || resolve(input) === resolve(output)) {
  throw Error("Usage: node share-prime-bitmap.mjs INPUT.lean DISTINCT_OUTPUT.lean");
}
const result = sharePrimeBitmap(readFileSync(input,"utf8"));
writeFileSync(output,result.output);
console.log(JSON.stringify({bits:result.bitsChecked, primes:result.count, compositeDigitsRemoved:result.compositeDigitsRemoved}));
