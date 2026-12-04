import {readFileSync} from "node:fs";
import {basename} from "node:path";

function witnessModules(stem, counts, add, importsFor) {
    const spec = counts.match(/^theorem count_ge : (\d+) ≤ a (\d+) := by\n  let hits : Finset \(ℕ × ℕ × ℕ\) := (\{[^\n]+\})$/m);
    const eqIndex = counts.indexOf("\ntheorem count_eq :");
    if (!spec || eqIndex < 0) throw new Error(`Unexpected witness count in ${stem}`);
    const [, k, n, hits] = spec;
    const triples = [...hits.matchAll(/\((\d+), (\d+), (\d+)\)/g)];
    const primeNames = triples.map(m => `prime${m[1]}`);
    if (BigInt(k) !== BigInt(triples.length) ||
        hits !== `{${triples.map(m => m[0]).join(", ")}}` ||
        new Set(primeNames).size !== triples.length) {
        throw new Error(`Unexpected finite witness list in ${stem}`);
    }
    const imports = ["FastWitness"];
    for (const [, p, s, t] of triples) {
        const module = `${stem}Witness${p}`;
        const half = (BigInt(p) - 1n) / 2n;
        const witness = `theorem witness${p} : WitnessAt ${n} (${p}, ${s}, ${t}) :=\n` +
            `  witnessAt_of_fast (n := ${n}) (p := ${p}) (s := ${s}) (t := ${t})\n` +
            `    prime${p} ⟨${half}, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide)\n\n`;
        add(module, "exact", witness, ["FastWitness", ...importsFor(witness)]);
        imports.push(module);
    }
    const cases = triples.map(m => `  · exact witness${m[1]}`).join("\n");
    const body = `attribute [local irreducible] OMA.S_oeis_a154404.a\n\n` +
        `private def exactHits : Finset (ℕ × ℕ × ℕ) := ${hits}\n\n` +
        `private theorem exactHits_valid : ∀ x ∈ exactHits, WitnessAt ${n} x := by\n` +
        `  intro x hx\n  simp only [exactHits, Finset.mem_insert, Finset.mem_singleton] at hx\n` +
        `  rcases hx with ${triples.map(() => "rfl").join(" | ")}\n${cases}\n\n` +
        `theorem count_ge : ${k} ≤ a ${n} :=\n` +
        `  count_ge_of_card_witnesses (n := ${n}) (k := ${k}) exactHits (by decide) exactHits_valid\n` +
        counts.slice(eqIndex);
    add(stem, "exact", body, imports);
}

function splitFinite(stem, source) {
    if (!/^(Four|Three|SecondThree|ThirdThree)Exact$/.test(stem)) throw new Error(`Unknown finite module ${stem}`);
    const seedStart = source.search(/^private theorem prime\d+ :/m);
    const primeStarts = [...source.matchAll(/^private theorem power(\d+)_1 :/gm)];
    const countStart = source.search(/^theorem count_ge :/m);
    const header = source.slice(0, seedStart);
    const namespace = header.match(/^namespace (\w+)$/m)?.[1];
    const footer = `end ${namespace}\n`;
    if (seedStart < 0 || !primeStarts.length || primeStarts[0].index <= seedStart ||
        countStart <= primeStarts.at(-1).index || !namespace || !source.endsWith(footer)) {
        throw new Error(`Unexpected exact proof layout in ${stem}`);
    }
    const modules = [];
    const declared = new Map();
    const add = (name, phase, body, dependencies) => {
        const imports = [...new Set(dependencies)].map(dep => `import ${dep}\n`).join("");
        modules.push({name, phase, source: imports + header + body + footer});
    };
    const seedsName = `${stem}Seeds`;
    const seeds = source.slice(seedStart, primeStarts[0].index);
    for (const line of seeds.trimEnd().split("\n")) {
        const match = line.match(/^private theorem (prime\d+) : Nat\.Prime \d+ := by norm_num$/);
        if (!match || declared.has(match[1])) throw new Error(`Unexpected seed in ${stem}: ${line}`);
        declared.set(match[1], seedsName);
    }
    // The seed certificates are imported by name. Only their visibility changes.
    add(seedsName, "prime-batch-1", seeds.replace(/^private theorem /gm, "theorem "), []);
    const importsFor = (body, own = "") => {
        const imports = [];
        for (const match of body.matchAll(/\bprime\d+\b/g)) {
            if (match[0] === own) continue;
            const owner = declared.get(match[0]);
            if (!owner) throw new Error(`Unresolved prime ${match[0]} in ${stem}`);
            imports.push(owner);
        }
        return imports;
    };
    for (const [i, start] of primeStarts.entries()) {
        const body = source.slice(start.index, primeStarts[i + 1]?.index ?? countStart);
        const prime = `prime${start[1]}`;
        const proves = [...body.matchAll(/^theorem (prime\d+) :/gm)];
        if (proves.length !== 1 || proves[0][1] !== prime || declared.has(prime)) {
            throw new Error(`Unexpected Lucas certificate for ${prime} in ${stem}`);
        }
        const name = `${stem}Prime${start[1]}`;
        const phase = i < Math.ceil(primeStarts.length / 2) ? "prime-batch-1" : "prime-batch-2";
        add(name, phase, body, importsFor(body, prime));
        declared.set(prime, name);
    }
    const counts = source.slice(countStart, -footer.length);
    witnessModules(stem, counts, add, importsFor);
    return modules;
}

const file = process.argv[2];
const stem = basename(file, ".lean");
process.stdout.write(JSON.stringify(splitFinite(stem, readFileSync(file, "utf8"))));
