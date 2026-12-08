// Reconstruct exact set-cover witnesses and check the minimum core count on the complete finite family.
const fs = require("node:fs");
const path = require("node:path");
const directory = __dirname;
const certificate = JSON.parse(fs.readFileSync(path.join(directory, "hereditary-minimality.json")));
const candidate = fs.readFileSync(process.argv[2], "utf8");
const bound = Array.from(candidate.matchAll(/checkedHints ⟨(\d+), \d+, 0x[0-9a-f]+⟩ \(by decide \+kernel\)/g), m => BigInt(m[1]));
if (bound.length !== 1983) throw Error("Incomplete canonical core catalogue");
const reverse = x => BigInt("0b"+x.toString(2).padStart(45,"0").split("").reverse().join(""));
const ranks = [12,13,14].map(n => {
    const source = fs.readFileSync(path.join(directory, "Rank"+n+".lean"), "utf8");
    return source.match(/def words : List Nat :=\s*([\s\S]*?)\n\ndef recognized/)[1].match(/\d+/g).map(BigInt);
});
const population = new Set(ranks.flat().flatMap(w => [w,reverse(w)]));
if (population.size !== 2892) throw Error("Wrong physical population");
const witnesses = certificate.unique_word_for_each_core.map(BigInt);
const counts = {};
for (const word of population) {
    const coverage = bound.filter(p => (word & p) === p).length;
    counts[coverage] = (counts[coverage] || 0) + 1;
}
for (let i=0; i<bound.length; i++) {
    const w = witnesses[i];
    if (!population.has(w) || (w & bound[i]) !== bound[i] || bound.some((p,j) => j !== i && (w & p) === p)) throw Error("No independent witness for core "+i);
}
if (JSON.stringify(counts) !== JSON.stringify(certificate.coverage_multiplicities)) throw Error("Wrong multiplicities");
console.log(JSON.stringify({population:population.size, indispensible_cores:bound.length, counts}));
