import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

// Replay the actual Lean hex literals, residue partitions and highest-bit position enumeration.
function replayBitmap(source) {
  function requireFact(value, message) {
    if (!value) throw new Error(message);
  }
  function definition(name) {
    const match = source.match(new RegExp("^def " + name + " [^\\n]*?:= (.+)$", "m"));
    requireFact(match, "Missing definition " + name);
    return match[1];
  }
  function pairs(name) {
    return Array.from(definition(name).matchAll(/\((\d+),(\d+)\)/g), m => [Number(m[1]), BigInt(m[2])]);
  }
  const head = pairs("headMasks"), tail = pairs("tailMasks");
  const stride = BigInt(definition("stride")), bound = BigInt(definition("bound"));
  const width = BigInt(definition("width")), prefixMod = Number(definition("prefixMod"));
  const widthMask = (1n << width) - 1n;
  const pats = new Map();
  const pattern = /^def pat(\d+) : BasisPattern := ⟨(\d+),(\d+),(\d+),(0x[0-9a-f]+)⟩$/gm;
  let testedBasisBits = 0;
  for (const match of source.matchAll(pattern)) {
    const [, name, modulus, maskText, invText, baseText] = match;
    const q = Number(modulus), mask = BigInt(maskText), inv = Number(invText), basis = BigInt(baseText);
    requireFact(Number(name) === q && q > 0 && BigInt(q) <= width, "Bad pattern modulus");
    requireFact(stride * BigInt(inv) % BigInt(q) === 1n, "Bad modular inverse");
    requireFact(basis >> BigInt(q) === (basis & widthMask), "Bad high-period identity");
    for (let i = 0; i < q; ++i) {
      const left = (basis >> BigInt(i)) & 1n;
      const right = (mask >> (stride * BigInt(i) % BigInt(q))) & 1n;
      requireFact(left === right, "Incorrect basis bit");
      testedBasisBits++;
    }
    pats.set(q, {q, inv, mask, basis});
  }
  const table = Array.from(definition("tables").matchAll(/pat(\d+)/g), m => pats.get(Number(m[1])));
  requireFact(table.length === tail.length && table.every((t, i) => t.q === tail[i][0] && t.mask === tail[i][1]), "Embedded table order");
  const familyText = source.match(/private def families [^\n]*:=\s*\[([^\]]+)\]/)[1];
  const families = Array.from(familyText.matchAll(/\((\d+),(\d+),(\d+)\)/g), m => {
    const [a, d, f] = m.slice(1).map(BigInt);
    requireFact(a > 0n && d > 0n && f > 0n && (5n*a*a*d + 1n) % f === 0n, "Invalid family");
    return {mod: 5n*a*d, f};
  });
  const parts = Array.from(source.matchAll(/^private def residuesPart(\d+) : List ℕ := \[([^\]]+)\]$/gm), m => ({id:Number(m[1]),rows:m[2].split(/\s*,\s*/).map(Number)}));
  let prefix = [1], mod = 278460;
  function extend(old, M, [q, mask]) {
    return old.flatMap(r => {
      const found=[];
      for (let t = 0; t < q; ++t) {
        const newR = r + M*t;
        if ((mask >> BigInt(newR % q)) & 1n) found.push(newR);
      }
      return found;
    });
  }
  for (const test of head.slice(0, 3)) {
    prefix = extend(prefix, mod, test);
    mod *= test[0];
  }
  const listed = parts.flatMap(p => p.rows);
  requireFact(mod === prefixMod && prefix.length === listed.length && prefix.sort((a,b)=>a-b).every((r,i)=>r===listed[i]), "Incorrect partition of first three masks");
  const fuel = Number(source.match(/^def positions [^\n]*:= collectPositions (\d+) /m)[1]);
  const ks=[], chunks=[];
  for (const {id,rows} of parts) {
    let rr = rows, M = mod;
    for (const test of head.slice(3)) {
      rr = extend(rr, M, test);
      M *= test[0];
    }
    requireFact(BigInt(M) === stride && parts[chunks.length].id === id, "Wrong stride or chunk identity");
    const chunk = {id,leaves:rr.length,occupiedLeaves:0,positions:0,maximumPositionsPerLeaf:0,familyTests:0};
    for (const r of rr) {
      const rN = BigInt(r);
      let bitmap = (1n << ((bound-rN)/stride+1n))-1n;
      for (const pat of table) {
        const h = BigInt((r%pat.q) * pat.inv % pat.q);
        bitmap &= ((pat.basis >> h) & widthMask);
        if (bitmap===0n) break;
      }
      const original = bitmap;
      let count = 0, reconstructed = 0n;
      while (bitmap !== 0n && count < fuel) {
        const t = BigInt(bitmap.toString(2).length-1);
        const bit = 1n << t;
        reconstructed |= bit;
        bitmap %= bit;
        const n = rN + stride*t;
        requireFact(n<=bound && n%278460n===1n, "Position outside the interval");
        if (n!==1n) {
          let found = false;
          for (const rule of families) {
            chunk.familyTests++;
            if ((n+rule.f) % rule.mod === 0n) {found = true; break;}
          }
          requireFact(found, "No family at "+n);
        }
        ks.push(Number((n-1n)/278460n));
        count++;
      }
      requireFact(original===reconstructed && bitmap===0n, "Fuel-exhausted bitmap");
      chunk.positions += count;
      if (count) chunk.occupiedLeaves++;
      chunk.maximumPositionsPerLeaf = Math.max(chunk.maximumPositionsPerLeaf,count);
    }
    chunks.push(chunk);
  }
  ks.sort((a,b)=>a-b);
  requireFact(ks.every((k,i)=>i===0||k>ks[i-1]), "Duplicate output index");
  const sum=field=>chunks.reduce((a,c)=>a+c[field],0);
  return {tables:table.length, testedBasisBits,families:families.length, width:Number(width),stride:String(stride),prefixes:listed.length,chunks:chunks.length,leaves:sum("leaves"),occupiedLeaves:sum("occupiedLeaves"),positions:sum("positions"),familyTests:sum("familyTests"),maximumPositionsPerLeaf:Math.max(...chunks.map(c=>c.maximumPositionsPerLeaf)),fuel,maximumChunkPositions:Math.max(...chunks.map(c=>c.positions)),maximumChunkFamilyTests:Math.max(...chunks.map(c=>c.familyTests)),perChunk:chunks,indexLines:ks.join("\n")+"\n"};
}

if (process.argv.length !== 3) throw new Error("Usage: node replay-compact-bitmaps.mjs RangeSeventeen.lean");
const file = readFileSync(process.argv[2]);
const digest = data => createHash("sha256").update(data).digest("hex");
if (digest(file) !== "972c149e2d385ba5bf3ead79f34c0002b24b30e75f7df2b085234e11b803f5e1") throw new Error("Incorrect compact Lean source");
const {indexLines, ...receipt} = replayBitmap(file.toString("utf8"));
receipt.indexSha256 = digest(indexLines);
if (receipt.indexSha256 !== "ab16bd55c0f7ffd1cc06eaf61ee43c1290c28ec524ddb924c4780ebf1b074b77") throw new Error("Canonical index checksum mismatch");
console.log(JSON.stringify(receipt, null, 2));
