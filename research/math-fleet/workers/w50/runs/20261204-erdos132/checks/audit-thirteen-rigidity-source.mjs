import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

function auditFiles(files, representatives) {
  const observed = new Set();
  let checkedRows = 0, linearIdentities = 0, verifiedRealizations = 0;
  const shapes = {};
  function check(condition, message) { if (!condition) throw new Error(message); }
  for (const source of files) {
    const sections = source.split(/(?=private theorem orbit[0-9]{3} )/).slice(1);
    for (const section of sections) {
      const proof = section.split(/\ndef profiles /)[0];
      const head = proof.match(/^private theorem orbit([0-9]{3})[\s\S]*?Realizes (\d+) f v\) :\s*Agrees v \[([\d,]+)\] := by/);
      check(head, "Could not parse a literal realization");
      const orbit = Number(head[1]), word = BigInt(head[2]);
      const ratios = head[3].split(",").map(Number);
      const n = ratios.length;
      const q = representatives[orbit];
      check(!observed.has(orbit) && word === BigInt(q[4]), "Wrong or repeated word in " + orbit);
      observed.add(orbit);
      const graph = Array.from({length: 13}, () => Array(13).fill(8));
      const frequency = Array(8).fill(0);
      let slot = 0n;
      for (let i = 0; i < 13; i++) for (let j = i + 1; j < 13; j++) {
        const c = Number((word >> (3n * slot++)) & 7n);
        graph[i][j] = graph[j][i] = c;
        frequency[c]++;
      }
      check(frequency.filter(Boolean).length === n && frequency.slice(n).every(x => x === 0) &&
        ratios.every(x => x > 0), "Inconsistent palette at " + orbit);
      const equations = [];
      const row = /have h(\d+) := row real \(⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩ : Rhombus\) \(by decide\)\r?\n\s*change v (\d+)\+v (\d+)-v (\d+)-v (\d+) = v (\d+)\+v (\d+)-v (\d+)-v (\d+) at h(\d+)/g;
      for (const item of proof.matchAll(row)) {
        const [index,a,b,c,d,p,...rest] = item.slice(1).map(Number);
        const tags = rest.slice(0,8);
        check(rest[8] === index && a !== b && c !== d &&
          graph[c][a] === graph[c][b] && graph[c][a] === graph[d][a] && graph[c][a] === graph[d][b],
          "Non-monochrome four-site row at " + orbit + "/" + index);
        const expected = [graph[a][p],graph[b][p],graph[c][p],graph[d][p],
          graph[a][0],graph[b][0],graph[c][0],graph[d][0]];
        check(tags.every((value,k) => value === expected[k]), "Packed-digit mismatch at " + orbit + "/" + index);
        const coeff = Array(n).fill(0);
        tags.forEach((v,k) => { if (v !== 8) coeff[v] += [1,1,-1,-1,-1,-1,1,1][k]; });
        equations[index] = coeff;
        checkedRows++;
      }
      check(equations.length === n - 1, "Wrong basis size");
      const candidates = [...proof.matchAll(/· change \((\d+):ℝ\)\*v (\d+)=\((\d+):ℝ\)\*v 0\r?\n\s*(rfl|linear_combination [^\r\n]+)/g)];
      check(candidates.length === n, "Wrong number of normalized coordinates at " + orbit);
      for (let k = 0; k < n; k++) {
        const [,left,variable,right,derivation] = candidates[k];
        check(Number(left) === ratios[0] && Number(variable) === k && Number(right) === ratios[k],
          "Wrong normalization goal at " + orbit + "/" + k);
        if (k === 0) { check(derivation === "rfl", "Anchor coordinate not reflexive"); continue; }
        const terms = derivation.replace(/^linear_combination /,"").split(/\s+\+\s+/).map(s => {
          const match = s.match(/^\((-?\d+)(?:\/(\d+))?:ℝ\)\*h(\d+)$/);
          check(match, "Invalid rational coefficient at " + orbit + "/" + k + ": " + s);
          return [BigInt(match[1]), BigInt(match[2] || "1"), Number(match[3])];
        });
        const denominator = terms.reduce((product, t) => product * t[1], 1n);
        for (let j = 0; j < n; j++) {
          const actual = terms.reduce((total,[num,den,index]) =>
            total + num * (denominator / den) * BigInt(equations[index][j]), 0n);
          const wanted = BigInt((j === k ? ratios[0] : 0) - (j === 0 ? ratios[k] : 0)) * denominator;
          check(actual === wanted, "Incorrect linear combination at " + orbit + "/" + k + "/" + j);
        }
        linearIdentities++;
      }
      const signature = [...ratios].sort((a,b) => a-b).join(",");
      shapes[signature] = (shapes[signature] || 0)+1;
      verifiedRealizations++;
    }
  }
  const missing = representatives.map((_,i) => i).filter(i => !observed.has(i));
  check(missing.join(",") === "124,151,213,214", "Wrong exceptional representatives");
  return {source_modules: files.length, representative_realizations: verifiedRealizations,
    verified_monochrome_rows: checkedRows, verified_signed_rational_linear_identities: linearIdentities,
    primitive_projective_spectra: shapes, exceptional_orbits: missing};
}

const [run] = process.argv.slice(2);
if (!run) throw new Error("Pass the 20261204-erdos132 run directory");
const representatives = readFileSync(join(run,"receipts/thirteen-word-orbits/representatives.tsv"),"utf8")
  .trimEnd().split(/\r?\n/).slice(1).map(line => line.split("\t"));
const files = [];
for (const directory of ["finite/extremal-spectra","finite/full-spectra"]) {
  const folder = join(run,directory);
  for (const name of readdirSync(folder).filter(n => /^Thirteen(?:Extremal|Rigid)Spectra\d\d\.lean$/.test(n)).sort()) {
    files.push(readFileSync(join(folder,name),"utf8"));
  }
}
console.log(JSON.stringify(auditFiles(files,representatives),null,2));
