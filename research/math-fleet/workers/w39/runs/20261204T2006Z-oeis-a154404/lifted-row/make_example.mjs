import {createHash} from "node:crypto";
import {readFileSync, writeFileSync} from "node:fs";

function deriveExample(cert) {
    function crt(parity, entries) {
        let M = 2n, R = BigInt(parity);
        for (const [rawMod, rawResidue] of entries) {
            const q = BigInt(rawMod), r = BigInt(rawResidue);
            let a = M, b = q, u = 1n, v = 0n;
            while (b !== 0n) {
                const k = a / b;
                [a,b] = [b,a % b];
                [u,v] = [v,u-k*v];
            }
            if (a !== 1n) throw new Error("Non-coprime CRT moduli");
            R += M * (((r-R)*u % q + q) % q);
            M *= q;
        }
        return [M,R];
    }
    const additions = cert.groups.flatMap(g=>g.moduli.map(m=>[m.modulus,m.residue]));
    const [B,R0] = crt(cert.base.parity,cert.base.residues);
    const [M,R] = crt(cert.base.parity,[...cert.base.residues,...additions]);
    const group = cert.groups.find(g=>g.k===2 && g.closed.some(([j,d])=>j===232 && d===5));
    if (!group || cert.base.period !== 10080) throw new Error("Missing archived hole");
    const q = [2207n,23725145626561n];
    if (!q.every(n=>group.moduli.some(m=>BigInt(m.modulus)===n))) throw new Error("Missing lift factors");
    const source = `import LiftedRowCover

namespace W39Lift232

open LiftedRowCover

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev M : ℕ := ${M}
abbrev R : ℕ := ${R}
abbrev B : ℕ := ${B}
abbrev R₀ : ℕ := ${R0}

private theorem coarse : Coarse M R B R₀ 10080 := by
  refine ⟨by decide, by decide, ?_⟩
  unfold Returns
  decide

`;
    let proofs = "";
    for (const [h,factor] of q.entries()) proofs += `private theorem point${h} : Point M R B R₀ 10080 2 232 5 ${h} ${factor} := by
  refine ⟨⟨by decide, by decide, ?_⟩, by decide, by decide⟩
  unfold Returns
  decide

`;
    return source + proofs + `theorem rejects_cell {n p s : ℕ} (hn : n % M = R) (hp : Nat.Prime p)
    (hs : s % 10080 = 232) : n ≠ p + Nat.fib s + 5 := by
  have points : ∀ h < 2, ∃ q, Point M R B R₀ 10080 2 232 5 h q := by
    intro h hh
    have cases_h : h = 0 ∨ h = 1 := by omega
    rcases cases_h with rfl | rfl
    · exact ⟨${q[0]}, point0⟩
    · exact ⟨${q[1]}, point1⟩
  exact reject_hole coarse (by decide : 0 < 2) points hn hp hs

end W39Lift232
`;
}

const [input, output] = process.argv.slice(2);
const bytes = readFileSync(input);
const sha = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
if (sha !== "ac3463951466c1d54d126f43e55c176d021fe7bd") throw new Error("Unexpected positive certificate");
writeFileSync(output, deriveExample(JSON.parse(bytes.toString("utf8"))));
