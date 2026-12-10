"use strict";
// Audit only finite mask/table coverage and the stated height consequences.
// This does not evaluate the packed forest certificates or replace the stock Lean check.
function auditFiniteMask(candidate, parent) {
  function must(ok, message) { if (!ok) throw new Error(message); }
  const targetMasks = [...parent.matchAll(/Nat\.testBit ([0-9]+)/g)].map(m => m[1]);
  must(targetMasks.length > 0 && new Set(targetMasks).size === 1, "Parent mask is not unique");
  const own = candidate.match(/def registeredMask : Nat := ([0-9]+)/);
  must(own && own[1] === targetMasks[0], "Candidate and registered masks differ");
  const rows = {};
  for (const name of ["ordinaryRows", "sixHoleRows"]) {
    const expression = new RegExp("def " + name + " : List Nat := \\[([\\s\\S]*?)\\]");
    const m = candidate.match(expression);
    must(m && /^[\s\d,]*$/.test(m[1]), "Missing nonnegative literal table: " + name);
    rows[name] = m[1].split(",").map(s => s.trim()).filter(Boolean).map(Number);
    must(rows[name].every(Number.isSafeInteger), "Unsafe row integer");
  }
  const composite = new Uint8Array(24990);
  for (let p = 2; p * p < composite.length; p++) {
    if (!composite[p]) for (let q = p * p; q < composite.length; q += p) composite[q] = 1;
  }
  const eligible = [];
  for (let w = 2626; w <= 24989; w++) if (w % 4 === 1 && !composite[w]) eligible.push(w);
  const mask = BigInt(own[1]);
  const survivors = eligible.filter((_, i) => (mask >> BigInt(i) & 1n) === 1n);
  const rejected = eligible.filter((_, i) => (mask >> BigInt(i) & 1n) === 0n);
  const union = [...rows.ordinaryRows, ...rows.sixHoleRows].sort((a, b) => a - b);
  must(union.length === new Set(union).size, "Repeated row");
  must(JSON.stringify(union) === JSON.stringify(rejected), "Exact rejected-set coverage differs");
  must(rows.ordinaryRows.length === 849 && rows.sixHoleRows.length === 73, "Unexpected row counts");
  function v2(n) { let v = 0; while (n > 0 && n % 2 === 0) { n /= 2; v++; } return v; }
  const height = survivors.map(w => ({w, v2_w_minus_1: v2(w - 1), maximum_s: v2(w - 1) - 1}));
  const at8 = height.filter(x => x.maximum_s >= 8);
  const at9 = height.filter(x => x.maximum_s >= 9);
  must(eligible.length === 1185 && survivors.length === 263 && rejected.length === 922, "Unexpected mask counts");
  must(Math.max(...height.map(x => x.maximum_s)) === 9, "Unexpected maximum height");
  must(JSON.stringify(at8.map(x => x.w)) === "[7681,11777,13313,15361]", "Unexpected height-eight bases");
  must(JSON.stringify(at9.map(x => x.w)) === "[13313,15361]", "Unexpected height-nine bases");
  return {
    status: "independent bounded integer computation; not a Lean or kernel verdict",
    interval: [2626,24989], prime_residue_mod_4: 1,
    eligible_count: eligible.length, survivor_count: survivors.length, rejected_count: rejected.length,
    ordinary_count: rows.ordinaryRows.length, six_hole_count: rows.sixHoleRows.length,
    row_union_equals_registered_rejection_set: true, row_union_has_no_duplicates: true,
    candidate_mask_equals_imported_mask: true,
    maximum_s: 9, s_at_least_8: at8, s_at_least_9: at9,
    survivor_list: survivors,
    calculation: "Sieve of Eratosthenes; zero-based increasing eligible-prime rank; exact BigInt mask; s<=v2(w-1)-1 from the height divisor",
    full_certificate_verifiers_evaluated: false
  };
}
if (typeof module !== "undefined") {
  module.exports = {auditFiniteMask};
  if (require.main === module) {
    const fs = require("node:fs"), crypto = require("node:crypto");
    if (process.argv.length !== 4) throw new Error("Usage: node finite-mask-audit.cjs Registered.lean parent.lean");
    const candidate = fs.readFileSync(process.argv[2]), parent = fs.readFileSync(process.argv[3]);
    const sha256 = data => crypto.createHash("sha256").update(data).digest("hex");
    const blob = data => crypto.createHash("sha1").update(Buffer.from("blob " + data.length + "\0")).update(data).digest("hex");
    if (candidate.length !== 497371 || sha256(candidate) !== "8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399" ||
        blob(candidate) !== "9e292f19a977978d8dc4a9fc75222d7b44f4ad1a" || blob(parent) !== "462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a") {
      throw new Error("Exact source-byte binding failed");
    }
    const result = auditFiniteMask(candidate.toString("utf8"), parent.toString("utf8"));
    result.source_bindings = {candidate_bytes:candidate.length,candidate_sha256:sha256(candidate),candidate_git_blob:blob(candidate),parent_git_blob:blob(parent)};
    process.stdout.write(JSON.stringify(result, null, 2) + "\n");
  }
}
