import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { createHash } from "node:crypto";

function wrapper(row) {
  const {gap:k,diameter:d,required_odd_primes:primes}=row;
  const bound=primes.at(-1), threshold=2*(k+1), coefficient=2*d;
  return [
    'import AdmissibleTransfer',
    'import Case'+k,'',
    '/-! Specialization of a kernel-checked bounded-gap classification to the canonical sieve. -/','',
    'namespace Fleet687.Progression',
    'open Fleet687.Component','',
    'theorem next_prime_bound_gap'+k+' {x z p : ℕ} (oldEnough : '+bound+' ≤ z) (zp : z < p)',
    '    (hp : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)',
    '    (gap : Erdos687.Y z+1 < '+threshold+'*p) :',
    '    Erdos687.Y x+1 ≤ 2*(Erdos687.Y z+1)+'+coefficient+'*p := by',
    '  have checked : Case'+k+'.primes.all (fun q => decide (q ≤ '+bound+' ∧ q.Prime ∧ q ≠ 2)) = true := by',
    '    decide +kernel',
    '  have old : ∀ q ∈ Case'+k+'.primes, q ≤ z ∧ q.Prime ∧ q ≠ 2 := by',
    '    intro q hq',
    '    have info : q ≤ '+bound+' ∧ q.Prime ∧ q ≠ 2 := of_decide_eq_true (List.all_eq_true.mp checked q hq)',
    '    exact ⟨info.1.trans oldEnough, info.2⟩',
    '  have bound := next_prime_bound_of_admissible (width := '+k+') (diameter := '+d+')',
    '    (by omega) zp hp only old Case'+k+'.upper (by omega)',
    '  omega','',
    '#print axioms next_prime_bound_gap'+k,'','end Fleet687.Progression','',
  ].join('\n');
}

const home = dirname(fileURLToPath(import.meta.url));
const cases = JSON.parse(readFileSync(join(home, "../admissible-components/kernel/manifest.json"))).cases;
const expected = JSON.parse(readFileSync(join(home, "manifest.json"))).cases;
const [arg, directory] = process.argv.slice(2);
const gap = Number(arg);
const row = cases.find(item => item.gap === gap);
if (!row || !directory) throw new Error("Usage: node export.mjs GAP OUTPUT_DIRECTORY");
const content = wrapper(row);
const bytes = Buffer.from(content);
const actual = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
if (actual !== expected.find(item => item.gap === gap).source_blob) throw new Error("specialization source digest mismatch");
mkdirSync(directory, {recursive: true});
writeFileSync(join(directory, "Transfer" + gap + ".lean"), bytes);
