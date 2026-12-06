import {createHash} from "node:crypto";
import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {join, dirname} from "node:path";
import {pathToFileURL} from "node:url";

/** Page the verified graph words without changing any coordinate, row action or basis. */
export function pageVerifiedBlocks(source, rows, group = 16) {
  const low = width => (1n << BigInt(width)) - 1n;
  const width = word => Math.max(1, word.toString(2).length);
  const pack = (values, stride) => values.reduceRight((word, next) => (word << BigInt(stride)) | BigInt(next), 0n);
  const chunk = (value, stride, index) => (value >> BigInt(stride * index)) & low(stride);
  const literal = value => "0x" + value.toString(16);
  function table(name, pages) {
    function subtree(first, last, indent) {
      if (last - first === 1) return indent + literal(pages[first]);
      const middle = first + Math.floor((last - first) / 2);
      return indent + "if i < " + middle + " then\n" + subtree(first, middle, indent + "  ") +
        "\n" + indent + "else\n" + subtree(middle, last, indent + "  ");
    }
    return "private def " + name + " (i : ℕ) : ℕ :=\n  if i < " + pages.length + " then\n" +
      subtree(0, pages.length, "    ") + "\n  else 0\n\n";
  }
  const blocks = /private def blockSizes : ℕ := (0x[0-9a-f]+)\n\nprivate def blockOffsets : ℕ := (0x[0-9a-f]+)\n\nprivate def blockData : ℕ := (0x[0-9a-f]+)\n\nprivate def rowBlock \(i : ℕ\) : ℕ × ℕ :=\n  let first := \(blockOffsets >>> \((\d+)\*i\)\).*?\n  let next := .*?\n  \(\(blockSizes >>> \((\d+)\*i\)\).*?\n    \(blockData >>> first\) % \(2\^\(next-first\)\)\)\n\n/;
  const b = source.match(blocks);
  if (!b) throw Error("missing original row block representation");
  const [sizes, offsets, data] = b.slice(1, 4).map(BigInt);
  const [oldOff, oldSize] = b.slice(4, 6).map(Number);
  const count = Math.ceil(rows / 16);
  const original = Array.from({length: count}, (_, i) => {
    const start = chunk(offsets, oldOff, i), stop = chunk(offsets, oldOff, i + 1);
    if (stop <= start) throw Error("nonpositive numbered block");
    return [chunk(sizes, oldSize, i), (data >> start) & low(stop - start), Number(stop - start)];
  });
  let checkedRows = 0;
  const widthHistogram = {};
  for (const [index, [description, data]] of original.entries()) {
    const w = Number(description & 15n), unit = 1n << BigInt(w), double = unit*unit;
    if (w < 4) throw Error("an encoded length lane is too narrow for the prefix sum");
    const sizes = description >> 4n, copies = ((1n << BigInt(16*w))-1n)/(double-1n);
    const filter = (unit-1n)*copies;
    let expectedStart = 0;
    for (let slot = 0; slot < 16 && 16*index+slot < rows; slot++) {
      const size = Number((sizes >> BigInt(w*slot)) & (unit-1n));
      const prefix = sizes & low(w*slot);
      const pairs = (prefix & filter) + ((prefix >> BigInt(w)) & filter);
      const start = Number(((pairs*copies) >> BigInt(14*w)) & (double-1n));
      if (start !== expectedStart || ((data >> BigInt(start)) & low(size)) !==
          ((data >> BigInt(expectedStart)) & low(size))) throw Error("row field offset changed");
      expectedStart += size;
      widthHistogram[w] = (widthHistogram[w] ?? 0) + 1;
      checkedRows++;
    }
  }
  if (checkedRows !== rows) throw Error("row field coverage differs");
  const indexedLookup = `/-- Add the earlier length fields in parallel. Pairing adjacent lanes leaves
at least four carry bits for the sum across all sixteen row lengths. -/
private def indexedRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let w := block.1 % 16
  let sizes := block.1 >>> 4
  let unit := 1 <<< w
  let double := unit*unit
  let copies := ((1 <<< (16*w))-1)/(double-1)
  let filter := (unit-1)*copies
  let sizesBefore := sizes % 2^(w*target)
  let pairs := (sizesBefore &&& filter) + ((sizesBefore >>> w) &&& filter)
  let offset := ((pairs*copies) >>> (14*w)) % double
  let count := (sizes >>> (w*target)) % unit
  (block.2 >>> offset) % 2^count

`;
  const pages = [];
  let maxPayload = 0;
  for (let first = 0; first < count; first += group) {
    const present = original.slice(first, first + group);
    const sw = Math.max(...present.map(entry => width(entry[0])));
    const starts = [0];
    let body = 0n;
    for (const [, payload, length] of present) {
      body |= payload << BigInt(starts.at(-1));
      starts.push(starts.at(-1) + length);
    }
    const ow = width(BigInt(starts.at(-1)));
    while (starts.length < group + 1) starts.push(starts.at(-1));
    if (sw >= 256 || ow >= 32) throw Error("page header exceeds its field width");
    const descriptors = pack(present.map(entry => entry[0]), sw);
    const bodyAndOffsets = pack(starts, ow) | (body << BigInt(ow * (group + 1)));
    const page = BigInt(sw + 256 * ow) | ((descriptors | (bodyAndOffsets << BigInt(sw * group))) << 13n);
    maxPayload = Math.max(maxPayload, width(page));
    pages.push(page);
  }
  function decode(i) {
    const page = pages[Math.floor(i / group)] ?? 0n;
    const slot = i % group, sw = Number(page & 255n), ow = Number((page >> 8n) & 31n);
    const descriptors = page >> 13n, offsets = descriptors >> BigInt(sw * group);
    const from = chunk(offsets, ow, slot), to = chunk(offsets, ow, slot + 1);
    const bytes = offsets >> BigInt(ow * (group + 1));
    return [chunk(descriptors, sw, slot), (bytes >> from) & low(to - from)];
  }
  for (let i = 0; i < count + group + 1; i++) {
    const [sz, value] = decode(i);
    const orig = original[i] ?? [0n, 0n];
    if (sz !== orig[0] || value !== orig[1]) throw Error("row block differs at " + i);
  }
  const rowLookup = table("rowDataPage", pages) +
    `private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let page := rowDataPage (i/${group})
  let slot := i%${group}
  let sizeWidth := page % 256
  let offWidth := (page >>> 8) % 32
  let sizes := page >>> 13
  let offsets := sizes >>> (sizeWidth*${group})
  let first := (offsets >>> (offWidth*slot)) % 2^offWidth
  let next := (offsets >>> (offWidth*(slot+1))) % 2^offWidth
  let body := offsets >>> (offWidth*${group+1})
  ((sizes >>> (sizeWidth*slot)) % 2^sizeWidth, (body >>> first) % 2^(next-first))

`;
  let updated = source.replace(b[0], () => rowLookup + indexedLookup);
  if (!updated.includes("(finiteRowWord block (i%16))")) throw Error("missing per-row lookup");
  updated = updated.replace("(finiteRowWord block (i%16))", "(indexedRowWord block (i%16))");
  const basePattern = /private def baseCenters : ℕ := (0x[0-9a-f]+)\n\nprivate def baseStarts : ℕ := (0x[0-9a-f]+)\n\nprivate def baseChanges : ℕ := (0x[0-9a-f]+)\n\nprivate def base \(i : ℕ\) : ℕ :=\n  let first := \(baseStarts >>> \((\d+)\*i\)\).*?\n  let past := .*?\n  let center := \(baseCenters >>> \((\d+)\*\(i\/(\d+)\)\)\).*?\n  Nat.xor center \(explicitChanges \(past-first\) \(baseChanges >>> \(8\*first\)\)\)\n\n/;
  const g = updated.match(basePattern);
  if (!g) {
    const direct = updated.match(/private def baseData : ℕ := (0x[0-9a-f]+)\n\nprivate def base \(i : ℕ\) : ℕ :=\n  \(baseData >>> \((\d+)\*i\)\) % 0x[0-9a-f]+/);
    if (!direct || rows > 256) throw Error("missing original basis representation");
    const bits = width(BigInt(direct[1]));
    return {source: updated, rows, blocks: count, bases: Math.ceil(rows/32), pages: pages.length,
      indexed_rows: checkedRows, field_widths: widthHistogram, basis_pages: 1, original_payload_bits: width(data), max_page_bits: maxPayload,
      original_basis_delta_bits: bits, max_basis_page_bits: bits};
  }
  const [centers, oldStarts, changes] = g.slice(1, 4).map(BigInt);
  const [beginWidth, centerWidth, baseGroup] = g.slice(4, 7).map(Number);
  const bases = Math.ceil(rows / 32), basePages = [];
  let maxBaseBits = 0;
  for (let left = 0; left < bases; left += baseGroup) {
    const n = Math.min(baseGroup, bases - left), first = chunk(oldStarts, beginWidth, left);
    const last = chunk(oldStarts, beginWidth, left + n);
    const starts = Array.from({length: baseGroup + 1},
      (_, j) => chunk(oldStarts, beginWidth, left + Math.min(j, n)) - first);
    const stride = width(last - first);
    if (stride >= 32) throw Error("basis page needs a wider header");
    const coords = (changes >> (8n * first)) & low(8n * (last - first));
    const center = chunk(centers, centerWidth, left / baseGroup);
    const tail = pack(starts, stride) | (coords << BigInt(stride * (baseGroup + 1)));
    const page = BigInt(stride) | ((center | (tail << BigInt(centerWidth))) << 5n);
    basePages.push(page);
    maxBaseBits = Math.max(maxBaseBits, width(page));
  }
  for (let i = 0; i < bases; i++) {
    const page = basePages[Math.floor(i / baseGroup)], stride = Number(page & 31n);
    const offset = page >> BigInt(5 + centerWidth), slot = i % baseGroup;
    const a = chunk(offset, stride, slot), b = chunk(offset, stride, slot + 1);
    const before = chunk(oldStarts, beginWidth, i), after = chunk(oldStarts, beginWidth, i+1);
    const stream = offset >> BigInt(stride * (baseGroup + 1));
    if (b-a !== after-before || ((stream >> (8n*a)) & low(8n*(b-a))) !==
        ((changes >> (8n*before)) & low(8n*(after-before))) ||
        ((page >> 5n) & low(centerWidth)) !== chunk(centers, centerWidth, Math.floor(i/baseGroup))) {
      throw Error("basis center or symmetric difference differs at " + i);
    }
  }
  const baseLookup = table("basePage", basePages) +
    `private def base (i : ℕ) : ℕ :=
  let page := basePage (i/${baseGroup})
  let slot := i%${baseGroup}
  let width := page % 32
  let center := (page >>> 5) % ${literal(1n << BigInt(centerWidth))}
  let offsets := page >>> ${5+centerWidth}
  let first := (offsets >>> (width*slot)) % 2^width
  let past := (offsets >>> (width*(slot+1))) % 2^width
  let changes := offsets >>> (width*${baseGroup+1})
  Nat.xor center (explicitChanges (past-first) (changes >>> (8*first)))

`;
  return {source: updated.replace(g[0], () => baseLookup), rows, blocks: count, bases, pages: pages.length,
    indexed_rows: checkedRows, field_widths: widthHistogram, basis_pages: basePages.length, original_payload_bits: width(data), max_page_bits: maxPayload,
    original_basis_delta_bits: width(changes), max_basis_page_bits: maxBaseBits};
}

/** Each source already packages its distance certificates in separate namespaces. */
export function pageFile(source, index, inputs, group) {
  if (index < 2) return {source, cases: []};
  const distances = index === 6 ? [6,7,8,9] : [index];
  const cases = [];
  for (const distance of distances) {
    const label = "Erdos64BoundedCycles.LocalDistance" + distance;
    const first = source.indexOf("namespace " + label + "\n");
    const last = source.indexOf("end " + label + "\n", first);
    if (first < 0 || last < first) throw Error("missing distance namespace: " + distance);
    const input = inputs.find(item => item.distance === distance);
    if (!input) throw Error("missing original row count: " + distance);
    const result = pageVerifiedBlocks(source.slice(first, last), input.rows, group);
    const {source: section, ...stats} = result;
    cases.push({distance, ...stats});
    source = source.slice(0, first) + section + source.slice(last);
  }
  return {source, cases};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [worker, output] = process.argv.slice(2);
  if (!worker || !output) throw Error("usage: node page_verified_words.mjs WORKER OUTPUT");
  const spec = JSON.parse(readFileSync(join(worker, "checker/verified-stock-packet.json")));
  const plan = JSON.parse(readFileSync(join(worker, "checker/paged-verified-words.json")));
  const digest = bytes => createHash("sha256").update(bytes).digest("hex");
  const completed = [];
  for (const file of spec.files) {
    const original = readFileSync(join(worker, file.source));
    if (digest(original) !== file.sha256) throw Error("original source changed: " + file.path);
    const expected = plan.files.find(row => row.path === file.path);
    if (!expected) throw Error("missing canonical target: " + file.path);
    const result = pageFile(original.toString("utf8"), file.index, spec.inputs, expected.block_group);
    const buf = Buffer.from(result.source);
    if (digest(buf) !== expected.sha256 || buf.length !== expected.bytes || buf.length > 512*1024 ||
        JSON.stringify(result.cases) !== JSON.stringify(expected.cases)) {
      throw Error("generated source or replay differs: " + file.path);
    }
    const dest = join(output, file.path);
    mkdirSync(dirname(dest), {recursive: true});
    writeFileSync(dest, buf);
    completed.push({path: file.path, bytes: buf.length, sha256: digest(buf), cases: result.cases});
  }
  const rows = completed.flatMap(file => file.cases).reduce((sum, c) => sum + c.indexed_rows, 0);
  if (rows !== 71134) throw Error("incomplete row coverage");
  console.log(JSON.stringify({rows, files: completed}, null, 2));
}
