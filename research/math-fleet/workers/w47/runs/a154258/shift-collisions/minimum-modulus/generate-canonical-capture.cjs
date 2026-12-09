"use strict";
const fs = require("node:fs");
const path = require("node:path");

function buildCanonicalCaptureData(profiles) {
  const primes = [];
  for (let number = 2; number < profiles.cutoff; number++) {
    if (primes.every(prime => number % prime !== 0)) primes.push(number);
  }
  const fibonacci = [0n, 1n];
  for (let index = 2; index <= 2 * profiles.endpoint; index++) {
    fibonacci.push(fibonacci[index - 1] + fibonacci[index - 2]);
  }
  const values = [9n, 14n, 17n, 22n, 30n, 59n];
  for (let index = 6; index <= profiles.endpoint; index++) {
    values.push(fibonacci[index] ** 2n + fibonacci[2 * index - 1]);
    if (index % 3 === 1) values.push(fibonacci[index] ** 2n + fibonacci[2 * index - 3]);
  }
  if (values.length !== profiles.N || new Set(values).size !== values.length) throw Error("sample");
  const residuals = values.map(() => values.map(() => 0n));
  const factors = values.map(() => values.map(() => []));
  let factorEntries = 0;
  for (let first = 0; first < values.length; first++) {
    for (let second = first + 1; second < values.length; second++) {
      const difference = values[first] < values[second] ? values[second] - values[first] : values[first] - values[second];
      let residual = difference;
      const removed = [];
      for (const prime of primes) {
        while (residual % BigInt(prime) === 0n) {
          residual /= BigInt(prime);
          removed.push(prime);
        }
      }
      if (residual <= 0n || removed.reduce((product, prime) => product * BigInt(prime), 1n) * residual !== difference) throw Error("factorization");
      residuals[first][second] = residuals[second][first] = residual;
      factors[first][second] = factors[second][first] = removed;
      factorEntries += removed.length;
    }
  }
  const negativeOptions = new Map();
  profiles.options.forEach((option, choice) => {
    if (option.label < 0) negativeOptions.set(option.m, choice);
  });
  const gcd = (first, second) => {
    while (second !== 0n) [first, second] = [second, first % second];
    return first;
  };
  let constructionPairs = 0, closedPairs = 0, retained = 0, largeProfiles = 0;
  const covered = new Set();
  const anchors = residuals.map((row, anchor) => {
    const generators = [...new Set(row.slice(anchor + 1))].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    const closure = new Set([0n, 1n]);
    for (const value of generators) {
      for (const previous of [...closure]) {
        closure.add(gcd(value, previous));
        constructionPairs++;
      }
    }
    const divisors = [...closure].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    for (const value of generators) {
      for (const divisor of divisors) {
        if (!closure.has(gcd(value, divisor))) throw Error("closure");
        closedPairs++;
      }
    }
    const choices = [];
    for (const divisor of divisors) {
      if (divisor <= 1n) continue;
      if (row.slice(0, anchor).some(value => value % divisor === 0n)) continue;
      const members = [];
      row.forEach((value, index) => {
        if (value % divisor === 0n) members.push(index);
      });
      if (members.length <= 2) continue;
      const mask = members.reduce((bits, index) => bits | 1n << BigInt(index), 0n);
      const choice = negativeOptions.get(mask.toString(16));
      if (choice === undefined || profiles.options[choice].n !== members.length) throw Error("profile");
      if (covered.has(choice)) throw Error("repeated canonical mask");
      covered.add(choice);
      choices.push({ divisor: String(divisor), choice, members });
    }
    retained += divisors.length;
    largeProfiles += choices.length;
    return { anchor, residuals: row.map(String), factors: factors[anchor], generators: generators.map(String), closure: divisors.map(String), choices };
  });
  if (covered.size !== negativeOptions.size) throw Error("negative coverage");
  return {
    values: values.map(String), anchors,
    metrics: {
      sample: values.length, cutoff: profiles.cutoff, factorizationPairs: values.length * (values.length - 1) / 2,
      factorEntries, constructionPairs, closedPairs, retained, largeProfiles,
      negativeProfiles: negativeOptions.size
    }
  };
}

function renderCanonicalAnchor(row) {
  const id=String(row.anchor).padStart(3,"0"), a=row.anchor;
  const list=(items,indent="  ")=>items.map(item=>indent+item).join(",\n");
  return `import CanonicalGcdCapture
import TenFactorSampleValues
import TenFactorData

namespace A154258.TenFactorCanonicalAnchor${id}

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

private def residualTable : Array Nat := #[
${list(row.residuals)}
]

def residual (index : Nat) : Nat := (residualTable[index]?).getD 0

private def factorTable : Array (List Nat) := #[
${list(row.factors.map(factors=>"["+factors.join(", ")+"]"))}
]

def factors (index : Nat) : List Nat := (factorTable[index]?).getD []

def generators : Finset Nat :=
  ([
${list(row.generators,"    ")}
  ] : List Nat).toFinset

def closure : Finset Nat :=
  ([
${list(row.closure,"    ")}
  ] : List Nat).toFinset

def support : Finset Nat := (Finset.range 255).filter (fun index => ${a} ≤ index)

def choiceForDivisor (${row.choices.length?"divisor":"_divisor"} : Nat) : Nat :=
${row.choices.map(choice=>`  if divisor = ${choice.divisor} then ${choice.choice} else`).join("\n")}${row.choices.length?"\n":""}  0

theorem factorizations :
    ∀ index ∈ Finset.range 255,
      ((values ${a} : Int) - (values index : Int)).natAbs =
        (factors index).prod * residual index := by
  decide +kernel

theorem factor_bounds :
    ∀ index ∈ Finset.range 255, ∀ factor ∈ factors index,
      0 < factor ∧ factor < 3000 := by
  decide +kernel

theorem zero_and_unique :
    residual ${a} = 0 ∧
      ∀ index ∈ Finset.range 255, residual index = 0 → index = ${a} := by
  decide +kernel

theorem generators_cover :
    ∀ index ∈ Finset.range 255, ${a} < index → residual index ∈ generators := by
  decide +kernel

theorem generators_closed :
    ∀ value ∈ generators, ∀ divisor ∈ closure,
      Nat.gcd value divisor ∈ closure := by
  decide +kernel

theorem closure_contains_zero : 0 ∈ closure := by
  decide +kernel

theorem profile_witnesses :
    ∀ divisor ∈ closure, 1 < divisor →
      (∀ index ∈ Finset.range ${a}, ¬ divisor ∣ residual index) →
      2 < ((Finset.range 255).filter (fun index => divisor ∣ residual index)).card →
      choiceForDivisor divisor ∈ Finset.range 5148 ∧
        labels (choiceForDivisor divisor) < 0 ∧
        (Finset.range 255).filter (fun index => divisor ∣ residual index) =
          masks (choiceForDivisor divisor) := by
  decide +kernel

theorem profiles_captured :
    ∀ divisor ∈ closure, 1 < divisor →
      (Finset.range 255).filter (fun index => divisor ∣ residual index) ⊆ support →
      2 < ((Finset.range 255).filter (fun index => divisor ∣ residual index)).card →
      ∃ choice ∈ Finset.range 5148, labels choice < 0 ∧
        (Finset.range 255).filter (fun index => divisor ∣ residual index) =
          masks choice := by
  intro divisor member greater supported large
  have earlier : ∀ index ∈ Finset.range ${a}, ¬ divisor ∣ residual index := by
    intro index before divides
    have below : index < ${a} := Finset.mem_range.mp before
    have inside : index ∈ Finset.range 255 := Finset.mem_range.mpr (by omega)
    have in_support := supported (Finset.mem_filter.mpr ⟨inside, divides⟩)
    have lower : ${a} ≤ index := (Finset.mem_filter.mp in_support).2
    omega
  obtain ⟨allowed, negative, exact_mask⟩ :=
    profile_witnesses divisor member greater earlier large
  exact ⟨choiceForDivisor divisor, allowed, negative, exact_mask⟩

/-- The least index selects its exact original mask for every prime at least 3000. -/
theorem large_prime_class_captured {prime : Nat}
    (is_prime : prime.Prime) (large_prime : 3000 ≤ prime)
    (minimal : ∀ index ∈ Finset.range 255,
      values index % prime = values ${a} % prime → ${a} ≤ index)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % prime = values ${a} % prime)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice < 0 ∧
      (Finset.range 255).filter
        (fun index => values index % prime = values ${a} % prime) = masks choice := by
  apply CanonicalGcdCapture.residue_class_captured (Finset.range 255) support
    values residual ${a} factors 3000 closure (Finset.range 5148) masks labels
    factorizations factor_bounds closure_contains_zero
    (CanonicalGcdCapture.suffix_closed_of_generators (Finset.range 255)
      residual ${a} generators closure zero_and_unique.1 generators_cover generators_closed)
    zero_and_unique.2 profiles_captured is_prime large_prime
  · intro index member
    obtain ⟨inside, same⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inside, minimal index inside same⟩
  · exact large

#print axioms factorizations
#print axioms factor_bounds
#print axioms zero_and_unique
#print axioms generators_cover
#print axioms generators_closed
#print axioms closure_contains_zero
#print axioms profile_witnesses
#print axioms profiles_captured
#print axioms large_prime_class_captured

end A154258.TenFactorCanonicalAnchor${id}
`;
}

const directory = process.argv[2] || __dirname;
const profiles = JSON.parse(fs.readFileSync(path.join(directory, "ten-factor-profiles.json"), "utf8"));
const data = buildCanonicalCaptureData(profiles);
for (const row of data.anchors) {
  const name = "TenFactorCanonicalAnchor" + String(row.anchor).padStart(3, "0") + ".lean";
  const expected = renderCanonicalAnchor(row);
  const actual = fs.readFileSync(path.join(directory, name), "utf8");
  if (actual !== expected) throw Error("Generated source mismatch for " + name);
}
console.log(JSON.stringify(data.metrics, null, 2));
