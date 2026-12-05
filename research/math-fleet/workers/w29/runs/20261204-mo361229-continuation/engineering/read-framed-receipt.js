/* Verify a GitHub Actions receipt with standard ECMAScript only.
 * The file evaluates to a function in a Node-free JavaScript runtime.
 * const readReceipt = eval(source)
 * const receipt = readReceipt(logText, "W29_RECEIPT_")
 * receipt.text("research-lean.stdout.log") yields a UTF-8 archive member.
 * receipt.bytes(name) yields a Uint8Array for binary files.
 */
(function receiptReader() {
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

  function base64(encoded) {
    const bytes = []
    let value = 0
    let bits = 0
    for (const char of encoded) {
      if (char === "=") break
      const digit = alphabet.indexOf(char)
      if (digit < 0) throw Error("Invalid base64 character")
      value = (value << 6) | digit
      bits += 6
      if (bits >= 8) {
        bits -= 8
        bytes.push((value >>> bits) & 255)
      }
    }
    return new Uint8Array(bytes)
  }

  function utf8(bytes) {
    const text = []
    for (let i = 0; i < bytes.length;) {
      let ch = bytes[i++]
      if (ch >= 240) ch = ((ch & 7) << 18) | ((bytes[i++] & 63) << 12) | ((bytes[i++] & 63) << 6) | (bytes[i++] & 63)
      else if (ch >= 224) ch = ((ch & 15) << 12) | ((bytes[i++] & 63) << 6) | (bytes[i++] & 63)
      else if (ch >= 192) ch = ((ch & 31) << 6) | (bytes[i++] & 63)
      text.push(String.fromCodePoint(ch))
    }
    return text.join("")
  }

  function sha256(bytes) {
    const size = Math.ceil((bytes.length + 9) / 64) * 64
    const padded = new Uint8Array(size)
    padded.set(bytes)
    padded[bytes.length] = 128
    for (let i = 0; i < 8; ++i) {
      padded[size - 1 - i] = Math.floor(bytes.length * 8 / 2 ** (8 * i)) & 255
    }
    const primes = []
    for (let i = 2; primes.length < 64; ++i) {
      if (!primes.some(p => p * p <= i && i % p === 0)) primes.push(i)
    }
    const fraction = x => ((x - Math.floor(x)) * 4294967296) >>> 0
    const rotate = (x, n) => (x >>> n) | (x << (32 - n))
    const state = primes.slice(0, 8).map(p => fraction(Math.sqrt(p)))
    const constants = primes.map(p => fraction(Math.cbrt(p)))
    const words = new Int32Array(64)
    const input = new DataView(padded.buffer)
    for (let offset = 0; offset < size; offset += 64) {
      for (let i = 0; i < 16; ++i) words[i] = input.getUint32(offset + 4 * i)
      for (let i = 16; i < 64; ++i) {
        const x = words[i - 15], y = words[i - 2]
        words[i] = words[i - 16] + (rotate(x, 7) ^ rotate(x, 18) ^ (x >>> 3))
          + words[i - 7] + (rotate(y, 17) ^ rotate(y, 19) ^ (y >>> 10))
      }
      let [a, b, c, d, e, f, g, h] = state
      for (let i = 0; i < 64; ++i) {
        const t = (h + (rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25))
          + ((e & f) ^ ((~e) & g)) + constants[i] + words[i]) | 0
        const u = ((rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22))
          + ((a & b) ^ (a & c) ^ (b & c))) | 0
        h = g; g = f; f = e; e = (d + t) | 0
        d = c; c = b; b = a; a = (t + u) | 0
      }
      for (const [i, x] of [a,b,c,d,e,f,g,h].entries()) state[i] = (state[i] + x) >>> 0
    }
    return state.map(x => x.toString(16).padStart(8, "0")).join("")
  }

  function inflate(input, size) {
    let bit = 0, index = 0
    const result = new Uint8Array(size)
    function take(count) {
      let bits = 0
      for (let i = 0; i < count; i++, bit++) {
        if ((bit >> 3) >= input.length) throw Error("Truncated deflate stream")
        bits |= ((input[bit >> 3] >> (bit & 7)) & 1) << i
      }
      return bits
    }
    function tree(lengths) {
      const max = Math.max(...lengths)
      const counts = Array(max + 1).fill(0)
      const next = counts.slice()
      const table = Array.from({length: max + 1}, () => new Map())
      for (const length of lengths) if (length) counts[length]++
      let code = 0
      for (let i = 1; i <= max; ++i) {
        code = (code + counts[i - 1]) << 1
        next[i] = code
      }
      lengths.forEach((len, sym) => { if (len) table[len].set(next[len]++, sym) })
      return table
    }
    function decode(table) {
      let code = 0
      for (let len = 1; len < table.length; len++) {
        code = (code << 1) | take(1)
        const symbol = table[len].get(code)
        if (symbol !== undefined) return symbol
      }
      throw Error("Invalid Huffman code")
    }
    const lengths = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
    const lengthExtra = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
    const distances = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
    const distanceExtra = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]
    let final = 0
    do {
      final = take(1)
      const mode = take(2)
      if (mode === 0) {
        bit = (bit + 7) & ~7
        const count = take(16)
        if ((count ^ take(16)) !== 65535) throw Error("Invalid uncompressed block")
        for (let i = 0; i < count; i++) result[index++] = take(8)
        continue
      }
      let literals, offsets
      if (mode === 1) {
        literals = tree(Array.from({length: 288}, (_, i) => i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8))
        offsets = tree(Array(32).fill(5))
      } else if (mode === 2) {
        const a = take(5) + 257, b = take(5) + 1, c = take(4) + 4
        const order = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
        const codeLength = Array(19).fill(0)
        for (let i = 0; i < c; ++i) codeLength[order[i]] = take(3)
        const alphabet = tree(codeLength), all = []
        while (all.length < a + b) {
          const symbol = decode(alphabet)
          if (symbol < 16) all.push(symbol)
          else {
            const count = symbol === 16 ? take(2) + 3 : symbol === 17 ? take(3) + 3 : take(7) + 11
            const value = symbol === 16 ? all[all.length - 1] : 0
            for (let i = 0; i < count; i++) all.push(value)
          }
        }
        if (all.length !== a + b) throw Error("Invalid dynamic Huffman table")
        literals = tree(all.slice(0, a))
        offsets = tree(all.slice(a))
      } else throw Error("Reserved deflate block")
      for (;;) {
        const symbol = decode(literals)
        if (symbol < 256) { result[index++] = symbol; continue }
        if (symbol === 256) break
        const length = lengths[symbol - 257] + take(lengthExtra[symbol - 257])
        const distanceCode = decode(offsets)
        const distance = distances[distanceCode] + take(distanceExtra[distanceCode])
        if (distance > index || index + length > size) throw Error("Invalid deflate backreference")
        for (let i = 0; i < length; ++i) { result[index] = result[index - distance]; index++ }
      }
    } while (!final)
    if (index !== size) throw Error("Uncompressed file size mismatch")
    return result
  }

  function members(data) {
    const view = new DataView(data.buffer, data.byteOffset, data.byteLength)
    const u16 = i => view.getUint16(i, true), u32 = i => view.getUint32(i, true)
    let tail = data.length - 22
    while (tail >= 0 && u32(tail) !== 0x06054b50) tail--
    if (tail < 0) throw Error("Missing ZIP directory")
    let p = u32(tail + 16)
    const files = new Map()
    for (let i = 0; i < u16(tail + 10); ++i) {
      if (u32(p) !== 0x02014b50) throw Error("Bad ZIP entry")
      const mode = u16(p + 10), compressed = u32(p + 20), size = u32(p + 24)
      const nameLength = u16(p + 28), name = utf8(data.subarray(p + 46, p + 46 + nameLength))
      const local = u32(p + 42)
      if (u32(local) !== 0x04034b50) throw Error("Bad local ZIP header")
      const begin = local + 30 + u16(local + 26) + u16(local + 28)
      const payload = data.subarray(begin, begin + compressed)
      if (files.has(name)) throw Error("Duplicate ZIP member " + name)
      files.set(name, () => {
        if (mode === 0) return payload
        if (mode === 8) return inflate(payload, size)
        throw Error("Unsupported ZIP compression " + mode)
      })
      p += 46 + nameLength + u16(p + 30) + u16(p + 32)
    }
    return files
  }

  return function readReceipt(log, prefix = "W29_RECEIPT_") {
    const lines = log.split(/\r?\n/).map(line => {
      const at = line.indexOf(prefix)
      return at < 0 ? "" : line.slice(at + prefix.length)
    }).filter(line => /^(HEADER|CHUNK|END) /.test(line))
    const header = JSON.parse(lines[0].slice(7))
    const pieces = lines.slice(1, -1).map(line => {
      const m = line.match(/^CHUNK (\d+)\/(\d+) ([A-Za-z0-9+/=]+)$/)
      if (!m) throw Error("Malformed receipt chunk")
      return m
    })
    if (pieces.length !== header.chunks || !pieces.every((m, i) => +m[1] === i + 1 && +m[2] === pieces.length)) {
      throw Error("Missing, reordered or duplicate receipt chunks")
    }
    const encoded = pieces.map(m => m[3]).join("")
    const data = base64(encoded)
    if (data.length !== header.bytes || sha256(data) !== header.sha256 || lines.at(-1) !== "END " + header.sha256) {
      throw Error("Invalid receipt fingerprint")
    }
    const files = members(data)
    const bytes = name => {
      const read = files.get(name)
      if (!read) throw Error("Missing ZIP member " + name)
      return read()
    }
    const text = name => utf8(bytes(name))
    const manifest = new Map()
    for (const row of text("SHA256SUMS").trim().split(/\r?\n/)) {
      const item = row.match(/^([0-9a-f]{64})\s+\*?(.+)$/)
      if (!item || manifest.has(item[2]) || sha256(bytes(item[2])) !== item[1]) throw Error("Invalid manifest row " + row)
      manifest.set(item[2], item[1])
    }
    for (const name of files.keys()) {
      if (name !== "SHA256SUMS" && !name.endsWith("/") && !manifest.has(name)) throw Error("Unmanifested member " + name)
    }
    return {header, encoded, manifest, bytes, text, sha256, names: Array.from(files.keys())}
  }
})()
