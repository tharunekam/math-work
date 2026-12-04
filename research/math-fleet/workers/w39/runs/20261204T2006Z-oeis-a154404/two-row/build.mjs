import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

function replayCover(cert, receipt) {
    const M = BigInt(receipt.crtModulus);
    const r = BigInt(receipt.crtResidue);
    const pairs = cert.residues.map(([q, value]) => [BigInt(q), BigInt(value)]);
    const product = pairs.reduce((acc, [q]) => acc * q, 2n);
    if (M !== product || r < 0n || r >= M || r % 2n !== BigInt(cert.parity)) {
        throw new Error("Invalid CRT modulus or residue");
    }
    if (cert.period !== 10080 || cert.shifts.join(",") !== "1,2") {
        throw new Error("Unexpected period or row shifts");
    }
    const seen = new Set();
    for (const [q, value] of pairs) {
        if (seen.has(q) || q <= 2n || r % q !== value) throw new Error("Invalid prime residue");
        for (let d = 2n; d * d <= q; d++) {
            if (q % d === 0n) throw new Error("Composite CRT modulus factor");
        }
        seen.add(q);
    }
    function gcd(a, b) {
        while (b !== 0n) [a, b] = [b, a % b];
        return a;
    }
    const bounds = [];
    let a = 0n, b = 1n;
    for (let index = 0; index < cert.period; index++) {
        if (index % 126 === 0) bounds.push([a.toString(), b.toString()]);
        for (const d of [1n, 2n]) {
            const g = gcd((r + M - (a + d) % M) % M, M);
            if (g <= 1n || M % g !== 0n || (a + d) % g !== r % g ||
                (g > 2n && (g + a + d) % M === r)) {
                throw new Error(`Coverage failed at Fibonacci index ${index}, shift ${d}`);
            }
        }
        [a, b] = [b, (a + b) % M];
    }
    if (a !== 0n || b !== 1n) throw new Error("The modular Fibonacci orbit did not close");
    bounds.push([a.toString(), b.toString()]);
    return {M: M.toString(), r: r.toString(), bounds};
}

function makeCoverModules(side, replay) {
  if(!['odd','even'].includes(side))throw Error('Unknown parity');
  const ns=side==='odd'?'W39OddRows':'W39EvenRows', {M,r,bounds}=replay;
  const modules = {};
  const names = ['FiniteRowCover.Segment.append','FiniteRowCover.no_sum_of_cycle'];
  const head=(imports)=>imports.map(s=>`import ${s}`).join('\n')+`

namespace ${ns}

open FiniteRowCover

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

`;
  const end = `end ${ns}
`;
  const data = ns + 'Data';
  const groups = [];
  const leaves = [];
  const state = i => i === 0 || i === bounds.length - 1 ? '(start modulus)' : `(${bounds[i][0]}, ${bounds[i][1]})`;
  const name=i=>'chunk'+String(i).padStart(2,'0');
  function join(labels) {
    if (labels.length === 1) return labels[0];
    const mid = Math.floor(labels.length / 2);
    return `(${join(labels.slice(0, mid))}.append ${join(labels.slice(mid))})`;
  }
  modules[data]=head(['FiniteRowCover'])+`abbrev modulus : ℕ := ${M}
abbrev residue : ℕ := ${r}

`+end;
  for (let group = 0; group < 8; group++) {
    const start = 10 * group, stop = start + 10;
    const module = ns + 'Batch' + group, label = 'batch' + group;
    let source = head([data]);
    const inner = [];
    for (let i = start; i < stop; i++) {
      const nm = name(i);
      source += `theorem ${nm} : Segment modulus residue ${state(i)} ${state(i+1)} 126 :=
  ⟨by decide, by decide⟩

`;
      inner.push(nm);
      leaves.push(nm);
    }
    source+=`theorem ${label} : Segment modulus residue ${state(start)} ${state(stop)} 1260 :=
  ${join(inner)}

`+end;
    modules[module] = source;
    groups.push(module);
    names.push(...inner.map(n=>`${ns}.${n}`),`${ns}.${label}`);
  }
  const final=ns+'Final';
  modules[final]=head([...groups,'WitnessLower'])+`theorem cycle : Segment modulus residue (start modulus) (start modulus) 10080 :=
  ${join(groups.map((_,i)=>'batch'+i))}

`+
    `theorem no_first_two_rows {n p s t : ℕ} (hn : n % modulus = residue) (hp : Nat.Prime p)
    (ho : Odd p) (ht : t = 1 ∨ t = 2) : n ≠ p + Nat.fib s + catalan t := by
  have h2 : 2 < p := by
    have hmin := hp.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  rcases ht with rfl | rfl
  · have hcat : catalan 1 = 1 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hcat]
    exact no_sum_of_cycle (M := modulus) (r := residue) (K := 10080) (s := s) (d := 1) (by decide) (by decide) (by decide) cycle hn hp h2 (Or.inl rfl)
  · have hcat : catalan 2 = 2 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hcat]
    exact no_sum_of_cycle (M := modulus) (r := residue) (K := 10080) (s := s) (d := 2) (by decide) (by decide) (by decide) cycle hn hp h2 (Or.inr rfl)

`+
    `theorem registered_witness_index {n p s t : ℕ} (hn : n % modulus = residue)
    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 3 ≤ t := by
  obtain ⟨hp, ho, _, _, ht, _, hsum⟩ := hw
  change 1 ≤ t at ht
  change p + Nat.fib s + catalan t = n at hsum
  by_contra! h
  have ht' : t = 1 ∨ t = 2 := by omega
  exact (no_first_two_rows hn hp ho ht') hsum.symm

`+end;
  names.push(`${ns}.cycle`,`${ns}.no_first_two_rows`,`${ns}.registered_witness_index`);
  const audit=ns+'Audit';
  modules[audit]=`import ${final}

example {n p s t : ℕ} (hn : n % ${M} = ${r}) (hp : Nat.Prime p)
    (ho : Odd p) (ht : t = 1 ∨ t = 2) : n ≠ p + Nat.fib s + catalan t :=
  ${ns}.no_first_two_rows hn hp ho ht

example {n p s t : ℕ} (hn : n % ${M} = ${r})
    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 3 ≤ t :=
  ${ns}.registered_witness_index hn hw

`+names.map(n=>`#print axioms ${n}`).join('\n')+'\n';
  return {modules, manifest:{side, modulus:M, residue:r, period:10080, chunk_size:126, chunks:leaves.length, data, groups, final, audit, names}};
}

const [side, output] = process.argv.slice(2);
if (!["odd", "even"].includes(side) || !output) throw new Error("Usage: node build.mjs odd|even OUTPUT");
const packet = dirname(fileURLToPath(import.meta.url));
const original = join(packet, "..", "theory", "joint-row-covers", "pair-" + side);
const inputs = {};
const hashes = {
    odd: ["413bd28ba7b4e83df87f2ebef89ebe879775cd3f", "6fd96b203110b3df36b4880094230419edeef17d"],
    even: ["d6cf931384a0cdc159ef186aa0a43b495dfaaea9", "6c1f628b31ae7500d48298435e99a8597ffb6bd8"]
};
const records = ["certificate", "receipt"].map((name, i) => {
    const bytes = readFileSync(join(original, name + ".json"));
    const digest = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
    if (digest !== hashes[side][i]) throw new Error("Input Git blob mismatch: " + name);
    inputs[name] = digest;
    return JSON.parse(bytes.toString("utf8"));
});
const result = makeCoverModules(side, replayCover(...records));
const out = resolve(output);
mkdirSync(out, {recursive: true});
for (const [name, source] of Object.entries(result.modules)) writeFileSync(join(out, name + ".lean"), source);
writeFileSync(join(out, "manifest.json"), JSON.stringify({...result.manifest, inputs}, null, 2) + "\n");
