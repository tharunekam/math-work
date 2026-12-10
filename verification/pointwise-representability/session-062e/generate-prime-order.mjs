import {readFileSync, writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function generate(rows){
  function factors(n){const out=[];for(let q=2;q*q<=n;q++)while(n%q===0){out.push(q);n/=q;}if(n>1)out.push(n);return out;}
  function listText(xs,per=6){const chunks=[];for(let i=0;i<xs.length;i+=per)chunks.push(xs.slice(i,i+per).map(([p,m])=>`(${p}, ${m})`).join(", "));return "["+chunks.join(",\n    ")+"]";}
  function declOptions(){return "set_option maxRecDepth 16384 in\nset_option maxHeartbeats 10000000 in\n";}
  const lines=[
"import Mathlib.Data.ZMod.Basic",
"import Mathlib.Tactic.ReduceModChar",
"import Mathlib.Tactic.NormNum.Prime",
"import Init.Omega",
"",
"/- Exact prime/order semantics for the original 575-row certificate by",
"   sess-20261208-1450-91c7b2. Formalization: sess-20261210-0106-062e.",
"   Source table: SunPeelingCertificateA639.rows, Git blob",
"   3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0.",
"   Every primality and modular-power statement below is proved in Lean.",
"   The coverage certificate explicitly witnesses every omitted composite.",
"   These finite facts do not establish pointwise representability or H2. -/",
"namespace SunPrimeOrderData062e",
"",
"def GoodRow (r : Nat × Nat) : Prop :=",
"  r.1.Prime ∧ 7 ≤ r.1 ∧ r.1 ≤ 9239 ∧ r.1 % 4 = 3 ∧",
"    orderOf (9 : ZMod r.1) = r.2",
"",
"def rows : List (Nat × Nat) := "+listText(rows),
""
];
  for(const [p,m] of rows){
    const fac=factors(m),uf=[...new Set(fac)];
    const simps=[];
    if(fac.length>1)simps.push("hq.dvd_mul");
    for(const f of uf)simps.push(`Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime ${f})`);
    if(fac.length>2)simps.push("or_assoc");
    lines.push(`private theorem row_${p} : GoodRow (${p}, ${m}) := by`,
"  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩",
"  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char) ?_",
"  intro q hq hd",
`  change q ∣ (${fac.join(" * ")} : Nat) at hd`,
`  simp only [${simps.join(",\n    ")}] at hd`,
`  rcases hd with ${fac.map(()=> "rfl").join(" | ")}`,
"  all_goals (reduce_mod_char; decide)",
"");
  }
  const blocks=[];
  for(let i=0;i<rows.length;i+=25){
    const ix=String(i/25).padStart(2,"0"),bname="block"+ix,subset=rows.slice(i,i+25);
    blocks.push(bname);
    lines.push(`private def ${bname} : List (Nat × Nat) := ${listText(subset)}`,"",
`private theorem ${bname}_sound (r : Nat × Nat) (hr : r ∈ ${bname}) : GoodRow r := by`,
`  simp only [${bname}, List.mem_cons, List.not_mem_nil, or_false] at hr`,
`  rcases hr with ${subset.map(()=> "rfl").join(" | ")}`);
    for(const [p]of subset)lines.push(`  · exact row_${p}`);
    lines.push("");
  }
  lines.push(declOptions().trimEnd(),
"theorem rows_sound (r : Nat × Nat) (hr : r ∈ rows) : GoodRow r := by",
`  change r ∈ ${blocks.reduceRight((rest,b,i)=>i===0?b+" ++ "+rest:"("+b+" ++ "+rest+")")} at hr`,
"  simp only [List.mem_append] at hr",
`  rcases hr with ${blocks.map((_,i)=>"h"+i).join(" | ")}`);
  blocks.forEach((b,i)=>lines.push(`  · exact ${b}_sound r h${i}`));
  lines.push("",declOptions().trimEnd(),
"theorem rows_length : rows.length = 575 := by decide",
"",
"/- A zero marker records a prime in rows; a nonzero marker is a proper",
"   divisor of the corresponding number. This includes all 4*k+7,",
"   0 ≤ k < 2309, without assuming their primality. -/");
  const pset=new Set(rows.map(r=>r[0]));
  const sieve=Array.from({length:2309},(_,k)=>{const p=4*k+7;return [p,pset.has(p)?0:factors(p)[0]];});
  lines.push(declOptions().trimEnd(),
"private def coverageSieve : List (Nat × Nat) := "+listText(sieve),"",
"private def validSieveEntry (r : Nat × Nat) : Bool :=",
"  decide (r.2 = 0) || decide (1 < r.2 ∧ r.2 < r.1 ∧ r.1 % r.2 = 0)",
"",
declOptions().trimEnd(),
"private theorem coverage_checked : coverageSieve.all validSieveEntry = true := by decide",
"",
declOptions().trimEnd(),
"private theorem coverage_indices : coverageSieve.map Prod.fst =",
"    (List.range 2309).map (fun k => 4 * k + 7) := by decide",
"",
declOptions().trimEnd(),
"private theorem coverage_primes :",
"    (coverageSieve.filter (fun r => decide (r.2 = 0))).map Prod.fst =",
"      rows.map Prod.fst := by decide",
"",
"private theorem prime_marker_zero (r : Nat × Nat) (hr : r ∈ coverageSieve)",
"    (hp : r.1.Prime) : r.2 = 0 := by",
"  have hv := List.all_eq_true.mp coverage_checked r hr",
"  rcases Bool.or_eq_true_iff.mp hv with hz | hc",
"  · exact of_decide_eq_true hz",
"  · have hc' : 1 < r.2 ∧ r.2 < r.1 ∧ r.1 % r.2 = 0 := of_decide_eq_true hc",
"    have hd : r.2 ∣ r.1 := Nat.dvd_of_mod_eq_zero hc'.2.2",
"    have he := (Nat.dvd_prime hp).mp hd",
"    omega",
"",
"/- Every prime in the specified progression and interval occurs in the",
"   original table. Proper-divisor witnesses exclude all omitted numbers. -/",
"theorem rows_complete {p : Nat} (hp : p.Prime) (hlo : 7 ≤ p)",
"    (hhi : p ≤ 9239) (hmod : p % 4 = 3) :",
"    ∃ m, (p, m) ∈ rows := by",
"  let k := p / 4 - 1",
"  have hk : k < 2309 := by dsimp [k]; omega",
"  have heq : 4 * k + 7 = p := by dsimp [k]; omega",
"  have hmem : p ∈ coverageSieve.map Prod.fst := by",
"    rw [coverage_indices]",
"    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, heq⟩",
"  have hprime : p ∈ rows.map Prod.fst := by",
"    rw [← coverage_primes]",
"    rcases List.mem_map.mp hmem with ⟨r, hr, rfl⟩",
"    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr",
"      ⟨hr, by simp [prime_marker_zero r hr hp]⟩, rfl⟩",
"  rcases List.mem_map.mp hprime with ⟨⟨q, m⟩, hqm, he⟩",
"  change q = p at he",
"  subst q",
"  exact ⟨m, hqm⟩",
"",
"/- Exact coverage and genuine multiplicative orders, with no assumed",
"   primality, guessed order, or discarded repeated order values. -/",
"theorem prime_order_table (p : Nat) :",
"    (p.Prime ∧ 7 ≤ p ∧ p ≤ 9239 ∧ p % 4 = 3) ↔",
"      ∃ m, (p, m) ∈ rows ∧ orderOf (9 : ZMod p) = m := by",
"  constructor",
"  · rintro ⟨hp, hlo, hhi, hmod⟩",
"    obtain ⟨m, hm⟩ := rows_complete hp hlo hhi hmod",
"    exact ⟨m, hm, (rows_sound (p, m) hm).2.2.2.2⟩",
"  · rintro ⟨m, hm, _⟩",
"    have hs := rows_sound (p, m) hm",
"    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩",
"",
"end SunPrimeOrderData062e",
"");
  return lines.join("\n");
}

const input = process.argv[2];
const output = process.argv[3];
if (!input || !output) throw new Error('Usage: node generate-prime-order.mjs <SunPeelingCertificateA639.lean> <SunPrimeOrderData062e.lean>');
const bytes = readFileSync(input);
const gitSha = createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex');
if (gitSha !== '3e67bacbc0da6ef5c2b9d0697bfe3b4f288696d0') throw new Error('Unexpected original source Git blob ' + gitSha);
const match = bytes.toString('utf8').match(/def rows : List Row := (\[[\s\S]*?\])\n/);
if (!match) throw new Error('Original literal row list missing');
const residue = match[1].replace(/\(\d+,\s*\d+\)/g, '').replace(/[\s,\[\]]/g, '');
if (residue) throw new Error('Unexpected row-list syntax');
const rows = [...match[1].matchAll(/\((\d+),\s*(\d+)\)/g)].map(m => [Number(m[1]), Number(m[2])]);
if (rows.length !== 575) throw new Error('Unexpected row count');
const result = generate(rows);
writeFileSync(output, result);
console.log(JSON.stringify({original_git_blob:gitSha, rows:rows.length, output_bytes:Buffer.byteLength(result), output_sha256:createHash('sha256').update(result).digest('hex')}));
