import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const defaultDir = fileURLToPath(new URL("../finite/", import.meta.url));
const finiteDir = path.resolve(process.argv[2] ?? defaultDir);
const shardDir = path.join(finiteDir, "physical-residue");
const text = fs.readFileSync(path.join(finiteDir, "PhysicalMinorCatalogue.lean"), "utf8");
function fromLean(array) {
  return JSON.parse(array.replaceAll("#[", "["));
}
const levels = fromLean(text.match(/^def catalogue : Catalogue := (#\[[\s\S]*?\n\])/m)[1]);
const leaves = fromLean(text.match(/^def terminalCodes : Array Nat := (#\[[\d,]+\])/m)[1]);
const bit = (value, position) => (value >>> position) & 1;
const range = length => Array.from({length}, (_, i) => i);
const selected = (mask, n) => range(n).filter(i => bit(mask, i));
const across = (left, right, predicate) => left.every(a => right.every(b => predicate(a,b)));
const pairs = (sites, predicate) => across(sites, sites, (a,b) => a === b || predicate(a,b));
function digits(value, n, base) {
  return range(n).map(() => {
    const digit = value % base;
    value = Math.floor(value / base);
    return digit;
  });
}
function signedDeterminant(matrix) {
  function expand(i, unused, sign, product) {
    if (i === 5) return sign * product;
    let total = 0;
    for (let j = 0; j < unused.length; j++) {
      const column = unused[j];
      const rest = unused.filter(k => k !== column);
      total += expand(i+1, rest, j%2 === 0 ? sign : -sign, product * matrix[i][column]);
    }
    return total;
  }
  return expand(0, range(5), 1, 1);
}
function decodePermutation(value, n) {
  const places = [];
  for (let i = 1; i <= n; i++) {
    places.unshift(value % i);
    value = Math.floor(value / i);
  }
  if (value !== 0) throw Error("Permutation word exceeds the factorial range");
  const unused = range(n);
  return places.map(j => unused.splice(j,1)[0]);
}
function bitsGraph(rows) {
  const n = rows.length;
  if (rows.some((row,i) => !Number.isInteger(row) || row < 0 || row >= 2**n || bit(row,i))) return false;
  return across(range(n), range(n), (i,j) => bit(rows[i],j) === bit(rows[j],i));
}
function accepts(rows, word) {
  const n = rows.length, tag = word % 8, data = Math.floor(word/8);
  const edge = (i,j) => bit(rows[i],j);
  const fixed = (i,j) => !edge(i,j);
  const left = selected(data % 1024, n), right = selected(Math.floor(data/1024), n);
  if (tag === 0) {
    if (left.length !== 5 || right.length !== 5) return false;
    const gram = left.map(i => right.map(j => edge(i,0)+edge(j,0)-edge(i,j)));
    return signedDeterminant(gram) % 3 !== 0;
  }
  if (tag === 1) return left.length === 4 && pairs(left,edge);
  if (tag === 2 || tag === 3) {
    if (left.length !== 2 || right.length !== 3 || !across(left,right,(a,b) => a !== b)) return false;
    if (tag === 2) return pairs(right,fixed) && across(left,right,edge);
    return pairs(left,fixed) && pairs(right,edge) && across(left,right,fixed);
  }
  if (tag === 4) {
    const [i,j,a,b,c,d] = digits(data,6,10), scope = [a,b,c,d];
    return [i,j,...scope].every(x => x<n) && i!==j && fixed(i,j)
      && across([i,j],scope,(a,b) => a!==b) && across([i,j],scope,fixed)
      && edge(a,b) && edge(c,d) && !(edge(a,c)&&edge(b,d)) && !(edge(a,d)&&edge(b,c));
  }
  if (tag === 5) {
    const target = levels[n][data % 64];
    if (!target || target.length !== n) return false;
    const perm = decodePermutation(Math.floor(data/64), n);
    return across(range(n),range(n),(i,j) => edge(perm[i],perm[j]) === bit(target[i],j));
  }
  return false;
}

const tags = ["nonzero_minor","four_clique","two_centres","frozen_triangle","failed_rectangle","relabel"];
const accepted = Object.fromEntries(tags.map(t => [t,0]));
const candidates = {};
for (const name of fs.readdirSync(shardDir)) {
  if (!/^PhysicalDirect_(seedPath|n[5-9])_\d+\.lean$/.test(name)) continue;
  const source = fs.readFileSync(path.join(shardDir,name),"utf8");
  const decl = /^def words_(seedPath|n[5-9])_(\d+)_(\d+) : Array Nat := (#\[[\d,]+\])/gm;
  for (const m of source.matchAll(decl)) {
    const [,family,row,offset,raw] = m, key = family+"/"+row;
    const words = candidates[key] ??= new Map();
    fromLean(raw).forEach((word,j) => {
      const k = Number(offset)+j;
      if (words.has(k)) throw Error("Duplicate mask "+key+"/"+k);
      words.set(k,word);
    });
  }
}
function verifyFamily(key, count, graph) {
  const words = candidates[key];
  if (!words || words.size !== count) throw Error("Missing mask family "+key);
  for (let k = 0; k < count; k++) {
    const word = words.get(k);
    if (word === undefined || !accepts(graph(k),word)) throw Error("Invalid witness "+key+"/"+k);
    accepted[tags[word%8]]++;
  }
}
const forced = [[0,1],[1,2],[3,4]], optional = [[0,2],[0,3],[1,3],[2,3],[0,4],[1,4],[2,4]];
function pathSeed(k) {
  return range(5).map(i => range(5).reduce((row,j) => {
    if (i===j) return row;
    const small=Math.min(i,j), large=Math.max(i,j);
    const matches=([a,b]) => a===small && b===large;
    const mandatory=forced.some(matches), index=optional.findIndex(matches);
    if (!mandatory && index<0) throw Error("Unclassified seed pair");
    const mark=mandatory || bit(k,index);
    return row + (mark ? 2**j : 0);
  },0));
}
verifyFamily("seedPath/0",128,pathSeed);
const byLevel={};
for (let n=5; n<=10; n++) {
  if (!levels[n].every(r=>r.length===n && bitsGraph(r))) throw Error("Malformed catalogue at "+n);
  if (n===10) break;
  byLevel[n]=levels[n].length*2**n;
  levels[n].forEach((row,i) => verifyFamily("n"+n+"/"+i,2**n,k =>
    [...row.map((r,j)=>r+bit(k,j)*2**n), k]));
}
if(leaves.length!==levels[10].length) throw Error("Terminal list length mismatch");
leaves.forEach((word,i) => {
  const [hub,...tips]=digits(word,4,10), graph=levels[10][i];
  if(new Set([hub,...tips]).size!==4 || !tips.every(t=>graph[t]===2**hub)) throw Error("Invalid terminal row "+i);
});
const total=Object.values(accepted).reduce((a,b)=>a+b,0);
if(total!==48704 || leaves.length!==52) throw Error("Unexpected numerical scope");
console.log(JSON.stringify({status:"passed",seed_masks:128,extensions:byLevel,
  checked_witnesses:total,tags:accepted,terminal_triples:leaves.length},null,2));
