function crc32(data) {
  let value = 0xffffffff;
  for (const byte of data) {
    value ^= byte;
    for (let bit = 0; bit < 8; bit++) {
      value = (value >>> 1) ^ ((value & 1) ? 0xedb88320 : 0);
    }
  }
  return (value ^ 0xffffffff) >>> 0;
}

function gunzipChecked(input, maximumBytes = 32 * 1024 * 1024) {
  if (input.length < 18 || input[0] !== 31 || input[1] !== 139 || input[2] !== 8) {
    throw Error("Invalid gzip header");
  }
  const flags = input[3];
  if (flags & 224) throw Error("Reserved gzip flags");
  let start = 10;
  if (flags & 4) {
    const extra = input[start] | (input[start + 1] << 8);
    start += 2 + extra;
  }
  for (const flag of [8, 16]) {
    if (flags & flag) {
      while (start < input.length - 8 && input[start++] !== 0) {}
    }
  }
  if (flags & 2) {
    const expected = input[start] | (input[start + 1] << 8);
    if ((crc32(input.slice(0, start)) & 65535) !== expected) throw Error("Header CRC");
    start += 2;
  }
  const end = input.length - 8;
  if (start >= end) throw Error("Truncated gzip");
  const trailer = new DataView(input.buffer, input.byteOffset + end, 8);
  const expectedLength = trailer.getUint32(4, true);
  if (expectedLength > maximumBytes) throw Error("Gzip output limit");
  const output = new Uint8Array(expectedLength);
  let cursor = 0;
  let bitCursor = start * 8;
  function bits(count) {
    if (bitCursor + count > end * 8) throw Error("Truncated deflate stream");
    let value = 0;
    for (let i = 0; i < count; i++, bitCursor++) {
      value |= ((input[bitCursor >>> 3] >>> (bitCursor & 7)) & 1) << i;
    }
    return value;
  }
  function huffman(lengths) {
    const counts = new Array(16).fill(0);
    for (const length of lengths) {
      if (length < 0 || length > 15) throw Error("Invalid Huffman length");
      if (length) counts[length]++;
    }
    const next = new Array(16).fill(0);
    const tables = Array.from({length: 16}, () => new Map());
    let code = 0;
    for (let length = 1; length <= 15; length++) {
      code = (code + counts[length - 1]) << 1;
      if (code + counts[length] > 2 ** length) throw Error("Oversubscribed Huffman code");
      next[length] = code;
    }
    lengths.forEach((length, symbol) => {
      if (length) tables[length].set(next[length]++, symbol);
    });
    return tables;
  }
  function symbol(tables) {
    let code = 0;
    for (let length = 1; length <= 15; length++) {
      code = code * 2 + bits(1);
      if (tables[length].has(code)) return tables[length].get(code);
    }
    throw Error("Invalid Huffman symbol");
  }
  const fixedLiteral = huffman(Array.from({length: 288}, (_, i) =>
    i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8));
  const fixedDistance = huffman(new Array(32).fill(5));
  const lengthBase = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengthExtra = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const distanceBase = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const distanceExtra = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final = false;
  while (!final) {
    final = bits(1) === 1;
    const kind = bits(2);
    if (kind === 0) {
      bitCursor = Math.ceil(bitCursor / 8) * 8;
      const length = bits(16);
      if ((length ^ bits(16)) !== 65535) throw Error("Stored block complement");
      if (cursor + length > output.length) throw Error("Stored output exceeds size");
      for (let i = 0; i < length; i++) output[cursor++] = bits(8);
      continue;
    }
    if (kind === 3) throw Error("Reserved deflate block");
    let literal = fixedLiteral;
    let distance = fixedDistance;
    if (kind === 2) {
      const literalCount = bits(5) + 257;
      const distanceCount = bits(5) + 1;
      const codeCount = bits(4) + 4;
      if (literalCount > 286) throw Error("Invalid literal count");
      const order = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
      const codeLengths = new Array(19).fill(0);
      for (let i = 0; i < codeCount; i++) codeLengths[order[i]] = bits(3);
      const codeTable = huffman(codeLengths);
      const lengths = [];
      const total = literalCount + distanceCount;
      while (lengths.length < total) {
        const code = symbol(codeTable);
        if (code < 16) {
          lengths.push(code);
          continue;
        }
        if (code === 16 && lengths.length === 0) throw Error("Missing repeated code");
        const repeat = code === 16 ? bits(2) + 3 : code === 17 ? bits(3) + 3 : bits(7) + 11;
        if (lengths.length + repeat > total) throw Error("Excess repeated code");
        const value = code === 16 ? lengths[lengths.length - 1] : 0;
        for (let i = 0; i < repeat; i++) lengths.push(value);
      }
      if (!lengths[256]) throw Error("Missing end-of-block symbol");
      literal = huffman(lengths.slice(0, literalCount));
      distance = huffman(lengths.slice(literalCount));
    }
    for (;;) {
      const value = symbol(literal);
      if (value === 256) break;
      if (value < 256) {
        if (cursor >= output.length) throw Error("Literal output exceeds size");
        output[cursor++] = value;
        continue;
      }
      const index = value - 257;
      if (index >= lengthBase.length) throw Error("Reserved length symbol");
      const length = lengthBase[index] + bits(lengthExtra[index]);
      const distanceSymbol = symbol(distance);
      if (distanceSymbol >= distanceBase.length) throw Error("Reserved distance symbol");
      const offset = distanceBase[distanceSymbol] + bits(distanceExtra[distanceSymbol]);
      if (offset > cursor || cursor + length > output.length) throw Error("Invalid LZ copy");
      for (let i = 0; i < length; i++) {
        output[cursor] = output[cursor - offset];
        cursor++;
      }
    }
  }
  if (Math.ceil(bitCursor / 8) !== end || cursor !== expectedLength) throw Error("Deflate end mismatch");
  if (crc32(output) !== trailer.getUint32(0, true)) throw Error("Gzip data CRC mismatch");
  return output;
}

function decodeUtf8(bytes) {
  const chunks = [];
  for (let i = 0; i < bytes.length; i += 8192) {
    chunks.push(String.fromCharCode(...bytes.slice(i, i + 8192)));
  }
  return decodeURIComponent(escape(chunks.join("")));
}

function untarChecked(bytes) {
  function string(start, length) {
    const field = bytes.slice(start, start + length);
    const end = field.indexOf(0);
    return decodeUtf8(end < 0 ? field : field.slice(0, end));
  }
  function octal(start, length) {
    const value = string(start, length).trim();
    if (!/^[0-7]*$/.test(value)) throw Error("Invalid tar numeric field");
    return value ? parseInt(value, 8) : 0;
  }
  const files = {};
  let offset = 0;
  let pax = {};
  while (offset + 512 <= bytes.length) {
    const header = bytes.slice(offset, offset + 512);
    if (header.every(value => value === 0)) {
      if (!bytes.slice(offset).every(value => value === 0)) throw Error("Nonzero tar trailer");
      return files;
    }
    let sum = 0;
    for (let i = 0; i < 512; i++) sum += i >= 148 && i < 156 ? 32 : header[i];
    if (sum !== octal(offset + 148, 8)) throw Error("Tar header checksum");
    const size = octal(offset + 124, 12);
    const name = string(offset, 100);
    const prefix = string(offset + 345, 155);
    const type = bytes[offset + 156];
    const start = offset + 512;
    if (start + size > bytes.length) throw Error("Truncated tar member");
    const data = bytes.slice(start, start + size);
    offset = start + Math.ceil(size / 512) * 512;
    if (type === 120) {
      pax = {};
      let cursor = 0;
      while (cursor < data.length) {
        let space = cursor;
        while (space < data.length && data[space] !== 32) space++;
        const length = Number(decodeUtf8(data.slice(cursor, space)));
        if (!Number.isInteger(length) || length <= space - cursor + 1 ||
            cursor + length > data.length || data[cursor + length - 1] !== 10) {
          throw Error("Invalid PAX field");
        }
        const record = decodeUtf8(data.slice(space + 1, cursor + length - 1));
        const equal = record.indexOf("=");
        if (equal < 1) throw Error("Invalid PAX assignment");
        pax[record.slice(0, equal)] = record.slice(equal + 1);
        cursor += length;
      }
      continue;
    }
    if (type === 53) continue;
    if (type !== 0 && type !== 48) throw Error("Unsupported tar entry");
    const path = pax.path ?? (prefix ? prefix + "/" + name : name);
    if (pax.size !== undefined && Number(pax.size) !== size) throw Error("PAX size disagreement");
    pax = {};
    if (!path || path.startsWith("/") || path.split("/").includes("..") || Object.hasOwn(files, path)) {
      throw Error("Unsafe or duplicate tar path");
    }
    files[path] = data;
  }
  throw Error("Missing tar trailer");
}

export { gunzipChecked, untarChecked, decodeUtf8 };
