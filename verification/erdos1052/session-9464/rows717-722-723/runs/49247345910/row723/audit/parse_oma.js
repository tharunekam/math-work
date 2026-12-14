
function parseOMA(log, u) {
  const fail = message => { throw new Error(message); };
  const canonical = x => Array.isArray(x) ? x.map(canonical) : x && typeof x === "object" ? Object.fromEntries(Object.keys(x).sort().map(k => [k, canonical(x[k])])) : x;
  const same = (a, b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  const metadata = x => Object.fromEntries(["kind", "path", "bytes", "sha256", "git_blob", "chunks"].map(k => [k, x[k]]));
  const validPath = p => typeof p === "string" && p.length && !p.startsWith("/") && !p.includes("\\") && p.split("/").every(x => x && x !== "." && x !== "..");
  const frames = [];
  for (const line of log.split(/\r?\n/)) {
    const m = line.match(/^\ufeff?\d{4}-\d\d-\d\dT\S+Z OMA_ARTIFACT_V1 (\{.*\})$/);
    if (!m) continue;
    const frame = JSON.parse(m[1]);
    if (u.utf8encode("OMA_ARTIFACT_V1 " + m[1]).length > 24576) fail("oversized frame");
    frames.push(frame);
  }
  const files = new Map();
  let complete = null, chunkCount = 0, payloadCount = 0, previousKey = null;
  for (const frame of frames) {
    if (complete) fail("frames after complete");
    if (frame.record === "payload") {
      const key = frame.kind + "\0" + frame.path;
      if (!["file", "manifest"].includes(frame.kind) || !validPath(frame.path) || files.has(key)) fail("bad or repeated payload");
      if (!Number.isSafeInteger(frame.bytes) || frame.bytes < 0 || !Number.isSafeInteger(frame.chunks) || frame.chunks !== Math.ceil(frame.bytes / 16384)) fail("bad payload size/count");
      if (!/^[0-9a-f]{64}$/.test(frame.sha256) || !/^[0-9a-f]{40}$/.test(frame.git_blob)) fail("bad payload digests");
      if (previousKey !== null) {
        const previous = files.get(previousKey);
        if (previous.parts.length !== previous.chunks) fail("incomplete previous payload");
      }
      files.set(key, {...metadata(frame), parts: []});
      previousKey = key;
      payloadCount++;
    } else if (frame.record === "chunk") {
      const key = frame.kind + "\0" + frame.path, file = files.get(key);
      if (!file || key !== previousKey || frame.total !== file.chunks || frame.index !== file.parts.length) fail("chunk ordering/index/count");
      const bytes = u.b64decode(frame.data);
      if (bytes.length !== Math.min(16384, file.bytes - frame.index * 16384)) fail("chunk bytes");
      file.parts.push(Array.from(bytes)); chunkCount++;
    } else if (frame.record === "complete") {
      const key = frame.manifest?.kind + "\0" + frame.manifest?.path;
      if (key !== "manifest\0__export_manifest__.json" || previousKey !== key || !files.has(key)) fail("bad complete binding");
      complete = frame;
    } else fail("unknown frame record");
  }
  if (!complete || !payloadCount) fail("missing complete export");
  const exports = [];
  let totalBytes = 0;
  for (const file of files.values()) {
    if (file.parts.length !== file.chunks) fail("missing payload parts");
    const bytes = new Uint8Array(file.bytes);
    let offset = 0;
    for (const part of file.parts) { bytes.set(part, offset); offset += part.length; }
    if (offset !== file.bytes || u.sha256(bytes) !== file.sha256 || u.gitblob(bytes) !== file.git_blob) fail("payload digest or byte mismatch: " + file.path);
    const text = u.utf8decode(bytes), reencoded = u.utf8encode(text);
    if (reencoded.length !== bytes.length || reencoded.some((x, i) => x !== bytes[i])) fail("UTF8 round trip: " + file.path);
    exports.push({...metadata(file), text}); totalBytes += bytes.length;
  }
  const by = new Map(exports.map(x => [x.path, x]));
  if (by.size !== exports.length) fail("duplicate payload paths");
  const indexPayload = by.get("__export_manifest__.json");
  if (!same(metadata(indexPayload), complete.manifest)) fail("complete manifest metadata differs");
  const index = JSON.parse(indexPayload.text);
  if (index.schema_version !== 1 || index.raw_chunk_bytes !== 16384 || index.max_line_bytes !== 24576 || !same(index.context, complete.context)) fail("index schema/context");
  const listed = new Set(), emitted = [], indexedOnly = [];
  for (const member of index.members) {
    if (!validPath(member.path) || listed.has(member.path)) fail("invalid/duplicate indexed path");
    listed.add(member.path);
    if (member.emitted === true) {
      const file = by.get(member.path);
      if (!file || !same(metadata(file), metadata(member)) || member.kind !== "file") fail("indexed file metadata mismatch");
      emitted.push(member);
    } else if (member.emitted === false) {
      if (by.has(member.path)) fail("indexed-only file emitted unexpectedly");
      indexedOnly.push(member);
    } else fail("index emitted flag");
  }
  if (emitted.length + 1 !== exports.length || index.emitted_text_bytes !== emitted.reduce((n, x) => n + x.bytes, 0)) fail("incomplete indexed text");
  return {exports, index, complete, payloads: payloadCount, chunks: chunkCount, frames: frames.length, reconstructed_bytes: totalBytes, emitted_members: emitted.length, indexed_only_members: indexedOnly.length};
}
