import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function dot(a, b) {
  return a.reduce((s, x, i) => s + BigInt(x) * BigInt(b[i]), 0n);
}

function gcd(a, b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b !== 0n) [a,b] = [b,a%b];
  return a;
}

function primitive(row) {
  const divisor = row.reduce(gcd, 0n) || 1n;
  const sign = row.find(x => x !== 0n) < 0n ? -1n : 1n;
  return row.map(x => x/(sign*divisor));
}

// Fraction-free elimination certifies linear independence over the rationals.
function rank(rows) {
  const pivots = [];
  for (const original of rows) {
    let row = original.map(BigInt);
    for (const {pivot, reduced} of pivots) {
      const multiplier = row[pivot];
      if (multiplier !== 0n) row = primitive(row.map((x,i) => x*reduced[pivot] - multiplier*reduced[i]));
    }
    const pivot = row.findIndex(x => x !== 0n);
    if (pivot !== -1) pivots.push({pivot, reduced: row});
  }
  return pivots.length;
}

function matrix(word, n) {
  const result = Array.from({length:n}, () => Array(n).fill(-1));
  let digit = 0;
  for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) result[i][j] = result[j][i] = Number(word[digit++]);
  return result;
}

function isCommonRhombus(colors, a, b, c, d) {
  const hue = colors[a][c];
  return new Set([a,b,c,d]).size === 4 && colors[b][c] === hue && colors[a][d] === hue && colors[b][d] === hue;
}

function equation(colors, a, b, c, d, x, y) {
  const coefficients = Array(6).fill(0n);
  for (const [anchor, sign] of [[a,1n],[b,1n],[c,-1n],[d,-1n]]) {
    if (x !== anchor) coefficients[colors[anchor][x]] += sign;
    if (y !== anchor) coefficients[colors[anchor][y]] -= sign;
  }
  return coefficients;
}

function validate(text, data) {
  let allEquations = 0, independent = 0;
  for (const record of data.rows) {
    const n = record.order, index = record.index;
    const block = text.match(new RegExp("def words"+n+" : List String := \\[([\\s\\S]*?)\\]"))[1];
    const words = [...block.matchAll(/"([0-5]+)"/g)].map(match => match[1]);
    const colors = matrix(words[index], n), basis = record.integer_nullspace_basis;
    const selected = record.independent_equations;
    if (rank(selected.map(q => q.v)) !== record.rank || rank(basis) !== 6-record.rank) {
      throw Error("Incorrect rank or nullity");
    }
    for (const q of selected) {
      const {a,b,c,d,x,y,v} = q;
      if (!isCommonRhombus(colors,a,b,c,d)) throw Error("Unequal radii in stated rhombus");
      if (primitive(equation(colors,a,b,c,d,x,y)).join() !== v.join()) throw Error("Wrong coefficient vector");
      independent++;
    }
    for (let a=0; a<n; a++) for (let b=a+1; b<n; b++) {
      for (let c=0; c<n; c++) for (let d=c+1; d<n; d++) {
        if (a>c || !isCommonRhombus(colors,a,b,c,d)) continue;
        for (let x=0; x<n; x++) for (let y=x+1; y<n; y++) {
          const row = equation(colors,a,b,c,d,x,y);
          if (basis.some(v => dot(row,v) !== 0n)) throw Error("Basis violates an actual polarization");
          allEquations++;
        }
      }
    }
  }
  return {rows: data.rows.length, independent_polarizations: independent, all_polarizations: allEquations};
}

const source = readFileSync(process.argv[2]);
const packet = JSON.parse(readFileSync(process.argv[3], "utf8"));
const gitBlob = createHash("sha1").update(Buffer.from("blob "+source.length+"\0")).update(source).digest("hex");
if (gitBlob !== packet.source_git_blob) throw Error("Wrong source revision");
console.log(JSON.stringify(validate(source.toString("utf8"), packet)));
