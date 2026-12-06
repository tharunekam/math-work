/** Reconstruct the compact distance-three candidate and replay every original scalar lookup. */
import {createHash} from "node:crypto";
import {mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {execFileSync} from "node:child_process";

function compactZeroColumns(source) {
  const tables = [];
  const field = /private def (guardPresence|growthGroup[4-9])Data : ℕ := (0x[0-9a-f]+)\n\nprivate def \1 \(i : ℕ\) : ℕ :=\n  \(\1Data >>> \((\d+)\*i\)\) &&& (\d+)/g;
  const expanded = new Map();
  function transform(declaration, name, literal, textWidth, textMask) {
    const width = Number(textWidth), mask = BigInt(textMask), initial = BigInt(literal);
    if (mask !== (1n << BigInt(width)) - 1n) throw Error("unexpected word mask");
    let used = 0n, data = initial;
    const words = [];
    while (data) {
      const value = data & mask;
      words.push(value);
      used |= value;
      data >>= BigInt(width);
    }
    const zeros = [], runs = [];
    let write = 0;
    for (let bit = 0; bit < width;) {
      if (!(used & (1n << BigInt(bit)))) {
        zeros.push(bit++);
        continue;
      }
      const first = bit;
      while (bit < width && (used & (1n << BigInt(bit)))) bit++;
      const length = bit - first;
      runs.push({first, length, write}); write += length;
    }
    if (!zeros.length || !write) return declaration;
    const pieces = [];
    for (const value of words) {
      let squeezed = 0n, restored = 0n;
      for (const {first, length, write} of runs) {
        const part = (value >> BigInt(first)) & ((1n << BigInt(length)) - 1n);
        squeezed |= part << BigInt(write);
      }
      for (const {first, length, write} of runs) {
        restored |= ((squeezed >> BigInt(write)) & ((1n << BigInt(length)) - 1n)) << BigInt(first);
      }
      if (restored !== value) throw Error("zero-column compression changed a word");
      pieces.push(squeezed);
    }
    let packed = 0n;
    for (let i = pieces.length - 1; i >= 0; i--) packed = (packed << BigInt(write)) | pieces[i];
    const squeezedMask = (1n << BigInt(write)) - 1n;
    for (let i = 0; i <= pieces.length; i++) {
      if (((packed >> BigInt(write*i)) & squeezedMask) !== (pieces[i] || 0n)) throw Error("wrong packed slot");
    }
    const key = zeros.join(",");
    let prelude = "";
    if (!expanded.has(key)) {
      const helper = "restore" + name.slice(0,1).toUpperCase() + name.slice(1) + "Bits";
      expanded.set(key, helper);
      const terms = runs.map(({first,length,write},i) => {
        let e = write ? "(z >>> " + write + ")" : "z";
        if (i+1 < runs.length) e = "(" + e + " &&& " + ((1n << BigInt(length)) - 1n) + ")";
        return first ? "(" + e + " <<< " + first + ")" : e;
      });
      prelude = "private def " + helper + " (z : ℕ) : ℕ :=\n  " + terms.join(" ||| ") + "\n\n";
    }
    tables.push({name, entries:words.length, width, packed_width:write, zero_bits:zeros});
    return prelude+"private def "+name+"PackedData : ℕ := 0x"+packed.toString(16)+"\n\n"+
      "private def "+name+"Packed (i : ℕ) : ℕ :=\n  ("+name+"PackedData >>> ("+write+"*i)) &&& "+squeezedMask+"\n\n"+
      "private def "+name+" (i : ℕ) : ℕ := "+expanded.get(key)+" ("+name+"Packed i)";
  }
  return {source:source.replace(field, transform), tables};
}

function differenceTable(source, name, stride) {
  const pattern = new RegExp("private def "+name+"Data : ℕ := (0x[0-9a-f]+)\\n\\nprivate def "+name+
    " \\(i : ℕ\\) : ℕ :=\\n  \\("+name+"Data >>> \\((\\d+)\\*i\\)\\) &&& (\\d+)");
  const match = source.match(pattern);
  if (!match) throw Error("missing monotone table " + name);
  const original = BigInt(match[1]), width = Number(match[2]), mask = BigInt(match[3]);
  const values = [], bases = [], offsets = [];
  for (let word = original; word; word >>= BigInt(width)) values.push(word & mask);
  for (let i = 0; i < values.length; i++) {
    if (i && values[i] < values[i-1]) throw Error("table order differs: " + name);
    if (!(i % stride)) bases.push(values[i]);
    offsets.push(values[i] - bases[bases.length-1]);
  }
  const offsetWidth = Math.max(...offsets.map(x => x.toString(2).length));
  function pack(parts, bits) {
    let value = 0n;
    for (let i = parts.length - 1; i >= 0; i--) value = (value << BigInt(bits)) | parts[i];
    return value;
  }
  const base = pack(bases, width), delta = pack(offsets, offsetWidth);
  const deltaMask = (1n << BigInt(offsetWidth)) - 1n;
  for (let i = 0; i < values.length + stride; i++) {
    const decoded = i >= values.length ? 0n :
      ((base >> BigInt((Math.floor(i/stride))*width)) & mask) + ((delta >> BigInt(i*offsetWidth)) & deltaMask);
    if (decoded !== ((original >> BigInt(width*i)) & mask)) throw Error("wrong prefix offset");
  }
  function define(label, word, size) {
    return "private def "+label+"Data : ℕ := 0x"+word.toString(16)+"\n\nprivate def "+label+
      " (i : ℕ) : ℕ :=\n  ("+label+"Data >>> ("+size+"*i)) &&& "+((1n<<BigInt(size))-1n);
  }
  const newText=define(name+"Base",base,width)+"\n\n"+define(name+"Offset",delta,offsetWidth)+
    "\n\nprivate def "+name+" (i : ℕ) : ℕ :=\n  if i < "+values.length+" then "+
    name+"Base (i/"+stride+") + "+name+"Offset i else 0";
  return {source:source.replace(pattern,newText),
          stats:{name,entries:values.length,original_width:width,stride,offset_width:offsetWidth,number_of_bases:bases.length}};
}

const [workerArg, outArg] = process.argv.slice(2);
if (!workerArg || !outArg) throw Error("usage: node compact_sparse_fields.mjs WORKER OUTPUT");
const worker = resolve(workerArg), out = resolve(outArg);
const spec = JSON.parse(readFileSync(join(worker,"checker/compact-three-sparse.json"),"utf8"));
const sha = text => createHash("sha256").update(text, "utf8").digest("hex");
const original = readFileSync(join(worker, spec.source), "utf8");
if (sha(original) !== spec.original_sha256) throw Error("original distance-three proof changed");
const compacted = compactZeroColumns(original);
const relative = differenceTable(compacted.source, "firstGuard", spec.relative_guard_offsets.stride);
if (sha(relative.source) !== spec.prepared_source.sha256 ||
    JSON.stringify(compacted.tables) !== JSON.stringify(spec.removed_zero_columns) ||
    JSON.stringify(relative.stats) !== JSON.stringify(spec.relative_guard_offsets)) {
  throw Error("scalar tables differ from the independently audited compression");
}
const project = mkdtempSync(join(tmpdir(), "w402-sparse-fields-"));
try {
  mkdirSync(join(project, "checker"));
  writeFileSync(join(project, "input.lean"), relative.source, "utf8");
  writeFileSync(join(project, "checker", "short-list-words.json"), JSON.stringify([spec.word_manifest]));
  const finalManifest = join(project, "checker", "segments.json");
  writeFileSync(finalManifest, JSON.stringify(spec.segment_manifest));
  execFileSync(process.execPath, [join(worker, "search", "short_list_words.mjs"), project, out], {stdio:"inherit"});
  execFileSync(process.execPath, [join(worker, "search", "segment_shell_rows.mjs"), worker, out, finalManifest], {stdio:"inherit"});
  const finalSource = readFileSync(join(out, spec.path));
  if (createHash("sha256").update(finalSource).digest("hex") !== spec.segment_manifest.source_sha256 ||
      finalSource.length > 524288) throw Error("final exact-source verification failed");
} finally {
  rmSync(project, {recursive: true, force: true});
}
