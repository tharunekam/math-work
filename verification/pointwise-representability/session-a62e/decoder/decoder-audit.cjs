/* Numeric realization check. No forbidden-residue or Lean acceptance claims.
 * Usage: node decoder-audit.cjs frozen-SunPeelingCertificateA639.lean
 * The input must be the exact a639 certificate from commit db79ccd269d3ebb8cf1eff2d3e2710ad52728ea1.
 */
"use strict";
function buildDecoderAudit(source, hash) {
  function check(p, what) { if (!p) throw new Error(what); }
  check(hash(source) === "681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686", "certificate SHA256");
  const literal = source.match(/def period : Nat := (\d+)/)[1];
  const raw = source.match(/def steps : List Step := \[([\s\S]*?)\]/)[1];
  const steps = [...raw.matchAll(/\((\d+), (\d+), (\d+)\)/g)].map(m => m.slice(1).map(Number));
  check(steps.length === 231 && steps.every(([q]) => q > 1), "original deletion radices");
  const Q = steps.map(s => BigInt(s[0]));
  const n = Q.length, N = Array(n + 1);
  N[n] = 2027025n;
  for (let i = n - 1; i >= 0; i--) N[i] = Q[i] * N[i + 1];
  check(N[0] === BigInt(literal), "full period");
  let checks = 0;
  const levels = [];
  for (let i = 0; i < n; i++) {
    const lower = N[i + 1];
    const bases = [0n, lower / 2n, lower - 1n];
    for (let t = 0n; t < Q[i]; t++) {
      for (const b of bases) {
        const lifted = b + t * lower;
        check(lifted < N[i], "bound at " + i);
        check(lifted % lower === b && lifted / lower === t, "recovery at " + i);
        checks++;
      }
    }
    levels.push({index:i, radix:Number(Q[i]), lower_digits:String(lower).length,
      lower_sha256:hash(String(lower)), digit_checks:Number(Q[i]) * bases.length});
  }
  const families = ["zero", "max", "alternating", "counter", "mirrored"];
  const samples = families.map((name,i) => {
    const digits = steps.map(([q],j) => [0,q-1,j%2?q-1:0,j%q,q-1-j%q][i]);
    const seed = [0,2027024,1,735,2027024][i];
    let code = BigInt(seed);
    for (let j=n-1; j>=0; j--) code += BigInt(digits[j]) * N[j+1];
    check(code < N[0], "sample bound " + name);
    let y = code;
    for (let j=0; j<n; j++) {
      check(y / N[j+1] === BigInt(digits[j]), "sample digit " + name);
      y %= N[j+1];
    }
    check(y === BigInt(seed), "sample seed " + name);
    return {name, length:n+1, seed, digits, code:String(code), roundtrip:true};
  });
  check(samples[0].code === "0" && BigInt(samples[1].code) === N[0]-1n, "endpoints");
  return {
    kind:"numeric_decoder_integer_review", session:"sess-20261210-0100-a62e", lean_verified:false,
    source_blob:"31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f", source_sha256:hash(source),
    basis:2027025, source_period:literal, source_steps:n, entire_period_reconstructed:true,
    digit_alternatives:steps.reduce((a,s)=>a+s[0],0), bases_per_digit:3,
    base_choices:["0","floor(lower_period/2)","lower_period-1"], total_lift_checks:checks,
    levels, samples, endpoints_exact:true,
    scope:"Every digit at every original stage was tested at three legal bases, plus five full round trips. No class avoidance, core assembly, universal proof or compiler acceptance is claimed."
  };
}
if (typeof module !== "undefined" && module.exports) module.exports = {buildDecoderAudit};
if (typeof require === "function" && typeof module !== "undefined" && require.main === module) {
  const fs=require("node:fs"), crypto=require("node:crypto");
  const hash=s=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
  const result=buildDecoderAudit(fs.readFileSync(process.argv[2],"utf8"),hash);
  process.stdout.write(JSON.stringify(result,null,2)+"\n");
}
