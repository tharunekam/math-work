import {createHash} from "node:crypto";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {dirname, join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {makeCoverModules} from "./render.mjs";

function fourOrbit(cert, receipt, side) {
    const M = BigInt(receipt.crtModulus), r = BigInt(receipt.crtResidue);
    const parity = side === "odd" ? 1 : 0;
    const moduli = cert.residues.map(([q, value]) => [BigInt(q), BigInt(value)]);
    if (cert.parity !== parity || cert.shifts.join(",") !== "1,2,5,14" ||
        cert.period !== 10080 || receipt.period !== cert.period || receipt.parity !== parity ||
        M !== moduli.reduce((acc, [q]) => acc * q, 2n) || r < 0n || r >= M ||
        r % 2n !== BigInt(parity) || moduli.some(([q, v]) => q <= 1n || r % q !== v)) {
        throw new Error("Invalid four-row CRT certificate");
    }
    const bounds = [];
    let a = 0n, b = 1n;
    for (let s = 0; s < cert.period; s++) {
        if (s % 126 === 0) bounds.push([a.toString(), b.toString()]);
        for (const d of [1n, 2n, 5n, 14n]) {
            const u = (r + M - (a + d) % M) % M;
            if (u === 0n || (u > 2n && M % u === 0n)) {
                throw new Error(`Potential gcd-equality exception at ${s}, ${d}`);
            }
            if (u % 2n !== 0n && !moduli.some(([q]) => u % q === 0n)) {
                throw new Error(`No divisibility witness at ${s}, ${d}`);
            }
        }
        [a, b] = [b, (a + b) % M];
    }
    if (a !== 0n || b !== 1n) throw new Error("Orbit failed to return to its starting state");
    bounds.push([a.toString(), b.toString()]);
    return {M: M.toString(), r: r.toString(), bounds};
}

function fourModules(renderBase, side, replay) {
    const v = renderBase(side, replay);
    const original = side === "odd" ? "W39OddRows" : "W39EvenRows";
    const ns = side === "odd" ? "W39OddFourRows" : "W39EvenFourRows";
    const rename = s => s.replaceAll(original, ns).replaceAll("FiniteRowCover", "FourRowCover");
    const {M, r} = replay;
    const modules = {};
    const originalNames = [v.manifest.data, ...v.manifest.groups];
    for (const name of originalNames) modules[rename(name)] = rename(v.modules[name]);
    const groups = v.manifest.groups.map(rename);
    const final = rename(v.manifest.final), audit = rename(v.manifest.audit);
    const oldFinal = v.modules[v.manifest.final];
    const stop = oldFinal.indexOf("theorem no_first_two_rows");
    if (stop < 0) throw new Error("Missing pinned cycle assembly");
    const cycle = rename(oldFinal.slice(0, stop));
    const shifts = [1, 2, 5, 14];
    const inclusions = ["Or.inl rfl", "Or.inr (Or.inl rfl)", "Or.inr (Or.inr (Or.inl rfl))", "Or.inr (Or.inr (Or.inr rfl))"];
    const cases = shifts.map((d, i) => `  · have hc : catalan ${i+1} = ${d} := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hc]
    exact forbid ${d} (${inclusions[i]})`).join("\n");
    modules[final] = cycle + `theorem no_first_four_rows {n p s t : ℕ} (hn : n % modulus = residue) (hp : Nat.Prime p)
    (ho : Odd p) (lo : 1 ≤ t) (hi : t ≤ 4) : n ≠ p + Nat.fib s + catalan t := by
  have h2 : 2 < p := by
    have hmin := hp.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  have forbid (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 14) : n ≠ p + Nat.fib s + d :=
    no_sum_of_cycle (M := modulus) (r := residue) (K := 10080) (s := s) (d := d)
      (by decide) (by decide) (by decide) cycle hn hp h2 hd
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl
${cases}

theorem registered_witness_index {n p s t : ℕ} (hn : n % modulus = residue)
    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 5 ≤ t := by
  obtain ⟨hp, ho, _, _, ht, _, hsum⟩ := hw
  change 1 ≤ t at ht
  change p + Nat.fib s + catalan t = n at hsum
  by_contra! h
  have h4 : t ≤ 4 := by omega
  exact (no_first_four_rows hn hp ho ht h4) hsum.symm

end ${ns}
`;
    const names = v.manifest.names.map(n => rename(n).replace(".no_first_two_rows", ".no_first_four_rows"));
    modules[audit] = `import ${final}

example {n p s t : ℕ} (hn : n % ${M} = ${r}) (hp : Nat.Prime p)
    (ho : Odd p) (lo : 1 ≤ t) (hi : t ≤ 4) : n ≠ p + Nat.fib s + catalan t :=
  ${ns}.no_first_four_rows hn hp ho lo hi

example {n p s t : ℕ} (hn : n % ${M} = ${r})
    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 5 ≤ t :=
  ${ns}.registered_witness_index hn hw

` + names.map(n => "#print axioms " + n).join("\n") + "\n";
    return {modules, manifest: {...v.manifest, data: rename(v.manifest.data), groups, final, audit, names}};
}

const [side, output] = process.argv.slice(2);
if (!["odd", "even"].includes(side) || !output) throw new Error("Usage: node build.mjs odd|even OUTPUT");
const packet = dirname(fileURLToPath(import.meta.url));
const original = join(packet, "..", "theory", "joint-row-covers", "four-shifts");
const index = side === "even" ? 1 : 3;
const inputs = {certificates: "98d6d4e713ac0d0ff1725bd9a6f92f00dbd6af5c",
                receipts: "194d54e74d99e7b4af2daeb531227bac55ae74b9"};
const records = Object.entries(inputs).map(([name, expected]) => {
    const bytes = readFileSync(join(original, name + ".json"));
    const actual = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
    if (actual !== expected) throw new Error("Input blob mismatch for " + name);
    return JSON.parse(bytes.toString("utf8"))[index];
});
const replay = fourOrbit(records[0], records[1], side);
const result = fourModules(makeCoverModules, side, replay);
const out = resolve(output);
mkdirSync(out, {recursive: true});
for (const [module, source] of Object.entries(result.modules)) {
    writeFileSync(join(out, module + ".lean"), source);
}
const manifest = {...result.manifest, shifts: [1, 2, 5, 14], minimum_index: 5, inputs, index};
writeFileSync(join(out, "manifest.json"), JSON.stringify(manifest, null, 2) + "\n");
