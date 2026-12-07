"use strict";

const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");

function unpackOriginalZip(bytes, archive) {
  const require = (check, message) => { if (!check) throw new Error(message); };
  const u16 = (p) => bytes[p] | (bytes[p + 1] << 8);
  const u32 = (p) => (bytes[p] | (bytes[p+1] << 8) | (bytes[p+2] << 16) | (bytes[p+3] << 24)) >>> 0;
  let end = -1;
  for (let p = bytes.length - 22; p >= Math.max(0, bytes.length - 65557); --p) {
    if (u32(p) === 0x06054b50 && p + 22 + u16(p+20) === bytes.length) { end = p; break; }
  }
  require(end >= 0 && u16(end+4) === 0 && u16(end+6) === 0, "Unsupported ZIP end record");
  const count = u16(end+10), start = u32(end+16);
  require(count > 0 && count !== 65535 && u16(end+8) === count && start + u32(end+12) === end,
    "Invalid single-disk ZIP central directory");
  const files = Object.create(null), ranges = [];
  let cursor = start;
  for (let i=0; i<count; ++i) {
    require(cursor+46 <= end && u32(cursor) === 0x02014b50, "Invalid central header");
    const flags = u16(cursor+8), method = u16(cursor+10), crc = u32(cursor+16);
    const packed = u32(cursor+20), size = u32(cursor+24), offset = u32(cursor+42);
    const n = u16(cursor+28), extra = u16(cursor+30), comment = u16(cursor+32);
    require(u16(cursor+34) === 0 && packed !== 0xffffffff && size !== 0xffffffff &&
      (flags & ~(2|4|8|2048)) === 0 && [0,8].includes(method), "Unsupported ZIP member encoding");
    require(cursor+46+n+extra+comment <= end, "Central entry exceeds directory");
    const name = archive.utf8(bytes.slice(cursor+46,cursor+46+n));
    require(/^[A-Za-z0-9._-]+$/.test(name) && ![".",".."].includes(name) && !(name in files),
      "Duplicate or non-flat receipt member");
    require(offset+30 <= start && u32(offset) === 0x04034b50 && u16(offset+6) === flags &&
      u16(offset+8) === method && u16(offset+26) === n, "Invalid local receipt header");
    require(archive.utf8(bytes.slice(offset+30,offset+30+n)) === name, "Member names disagree");
    if ((flags & 8) === 0) require(u32(offset+14) === crc && u32(offset+18) === packed &&
      u32(offset+22) === size, "Local CRC or sizes disagree");
    const data = offset+30+n+u16(offset+28);
    require(data+packed <= start, "ZIP payload exceeds local region");
    const content = bytes.slice(data,data+packed);
    let plain;
    if (method === 0) {
      require(packed === size, "Stored ZIP size mismatch"); plain = content;
    } else {
      const gzip = new Uint8Array(18+packed);
      gzip.set([31,139,8,0,0,0,0,0,0,255],0); gzip.set(content,10);
      for (let j=0;j<4;j++) { gzip[10+packed+j] = (crc >>> (j*8)) & 255;
        gzip[14+packed+j] = (size >>> (j*8)) & 255; }
      plain = archive.gunzip(gzip);
    }
    require(plain.length === size && archive.crc32(plain) === crc, "Receipt member integrity mismatch");
    files[name] = plain;
    ranges.push({offset,end:data+packed,flags,crc,packed,size});
    cursor += 46+n+extra+comment;
  }
  require(cursor === end, "Unparsed central records");
  ranges.sort((x,y)=>x.offset-y.offset);
  require(ranges[0].offset === 0, "Unexpected ZIP prefix");
  for (let i=0;i<ranges.length;i++) {
    const r = ranges[i], next = i+1<ranges.length?ranges[i+1].offset:start, gap = next-r.end;
    if ((r.flags & 8) === 0) require(gap === 0, "Overlapping header or unexpected padding");
    else {
      require(gap === 12 || gap === 16, "Invalid streamed ZIP descriptor length");
      if (gap === 16) require(u32(r.end) === 0x08074b50, "Invalid descriptor signature");
      const p = r.end+(gap===16?4:0);
      require(u32(p) === r.crc && u32(p+4) === r.packed && u32(p+8) === r.size,
        "Stream descriptor disagrees with the central entry");
    }
  }
  return files;
}

function recoverArchive(log, api, unpack, pin) {
  const check = (ok, message) => { if (!ok) throw Error(message); };
  const scan = (regex) => Array.from(log.matchAll(regex));
  const metadata = scan(/W9061571_ARTIFACT (\{[^\r\n]*\})/g);
  const replay = scan(/W9061571_RECEIPT ([A-Za-z0-9+/=]+)/g);
  const chunks = scan(/W9061571_ZIP (\d+)\/(\d+) ([A-Za-z0-9+/=]+)/g);
  check(metadata.length === 1 && replay.length === 1, "Missing or repeated artifact metadata");
  const m = JSON.parse(metadata[0][1]), receiptBytes = api.base64(replay[0][1]);
  const receipt = JSON.parse(api.utf8(receiptBytes));
  for (const key of ["run","job","attempt","artifact_id","sha256","bytes"]) {
    check(m[key] === pin[key], "Unexpected recovered " + key);
  }
  check(Number.isSafeInteger(m.chunks) && m.chunks > 0 && m.chunks === chunks.length,
    "Incomplete original ZIP transcript");
  const parts = new Array(m.chunks);
  for (const [, rawIndex, rawCount, encoded] of chunks) {
    const i = Number(rawIndex);
    check(Number(rawCount) === m.chunks && Number.isSafeInteger(i) &&
      i >= 0 && i < m.chunks && parts[i] === undefined, "Duplicate or out-of-range archive part");
    parts[i] = api.base64(encoded);
  }
  const zipped = new Uint8Array(parts.reduce((n,x) => n+x.length, 0));
  let pos = 0;
  for (const part of parts) { zipped.set(part,pos); pos += part.length; }
  check(zipped.length === pin.bytes && api.sha256(zipped) === pin.sha256, "Original ZIP digest mismatch");
  const files = unpack(zipped,api);
  const checksums = Object.create(null);
  for (const line of api.utf8(files.SHA256SUMS).trimEnd().split("\n")) {
    const mat = line.match(/^([0-9a-f]{64})  \.\/([A-Za-z0-9._-]+)$/);
    check(mat && !(mat[2] in checksums) && mat[2] in files, "Invalid or repeated SHA member");
    checksums[mat[2]] = mat[1];
    check(api.sha256(files[mat[2]]) === mat[1], "Member checksum differs");
  }
  check(!("SHA256SUMS" in checksums) && Object.keys(checksums).length === Object.keys(files).length-1,
    "Digest inventory is incomplete");
  const verdict = JSON.parse(api.utf8(files["verdict.json"]));
  const inputs = JSON.parse(api.utf8(files["input.json"]));
  const sourcePins = {
    run: pin.run, job: pin.job, worker_commit: pin.worker, base: pin.base, fork: pin.fork,
    source_git: pin.source_git, source_sha256: pin.source_sha256, artifact_sha256: pin.sha256,
    verdict_sha256: api.sha256(files["verdict.json"])
  };
  for (const [key,val] of Object.entries(sourcePins)) check(receipt[key] === val, "Receipt " + key + " differs");
  check(inputs.worker_commit === pin.worker && inputs.canonical_base === pin.base &&
    inputs.fork_head === pin.fork, "Original artifact input identities differ");
  check(verdict.ok === true && verdict.verdict === "accepted" && verdict.errors.length === 0 &&
    verdict.theorem === "OMA.solution" && verdict.target === pin.target &&
    verdict.file === pin.path && verdict.type === "step", "Original verdict is not this accepted theorem");
  check(api.utf8(files["checker.exit"]).trim() === "0" &&
    api.utf8(files["lint.exit"]).trim() === "0", "Unsuccessful original check");
  const lint = JSON.parse(api.utf8(files["lint.json"]));
  for (const key of ["file","target","type","theorem","ok"]) {
    check(lint[key] === verdict[key] && receipt[key] === verdict[key], "Mismatch among original reports");
  }
  check(Array.isArray(lint.errors) && lint.errors.length === 0, "Original lint reported errors");
  const markers = Array.from(verdict.log.matchAll(/^OMA_AUDIT_[0-9a-f]{32}$/gm));
  check(verdict.log.length < 6000 && markers.length === 1 &&
    !/:\d+:\d+: (?:warning|error):/.test(verdict.log), "Truncated or impure original compiler report");
  const tail = verdict.log.slice(markers[0].index + markers[0][0].length).trim();
  let axioms = [];
  if (tail !== "'OMA.solution' does not depend on any axioms") {
    const list = tail.match(/^'OMA\.solution' depends on axioms: \[([^\]]*)\]$/);
    check(list, "Missing unambiguous original compiler axiom report");
    axioms = list[1].split(", ");
  }
  check(axioms.every(x => ["propext","Classical.choice","Quot.sound"].includes(x)) &&
    JSON.stringify(axioms) === JSON.stringify(receipt.axioms), "Unapproved or mismatched axioms");
  return {zipped,files,receipt,receiptBytes,checksums};
}

if (require.main === module) {
  const [transcript, pins, destination] = process.argv.slice(2);
  if (!transcript || !pins || !destination) throw Error("Usage: node recover_artifact.cjs JOB_LOG API_PINS OUTPUT");
  const decoder = fs.readFileSync(path.join(__dirname,"portable_archive.js"));
  const git = crypto.createHash("sha1").update("blob " + decoder.length + "\0").update(decoder).digest("hex");
  assert.equal(git, "ba3123155ef38c3a85eb151de1bb2bc04b5093ca");
  const api = vm.runInNewContext(decoder.toString("utf8"), {Uint8Array,Uint16Array,Uint32Array,Int32Array});
  const result = recoverArchive(fs.readFileSync(transcript,"utf8"),api,unpackOriginalZip,
    JSON.parse(fs.readFileSync(pins,"utf8")));
  fs.mkdirSync(destination,{recursive:true});
  for (const [name,bytes] of Object.entries(result.files)) fs.writeFileSync(path.join(destination,name),bytes);
  fs.writeFileSync(path.join(destination,"original-artifact.zip"),result.zipped);
  fs.writeFileSync(path.join(destination,"replay-receipt.json"),result.receiptBytes);
  console.log(JSON.stringify({bytes:result.zipped.length,members:Object.keys(result.files).length,
    original_archive_sha256:api.sha256(result.zipped),run:result.receipt.run,job:result.receipt.job}));
}
module.exports = {unpackOriginalZip,recoverArchive};
