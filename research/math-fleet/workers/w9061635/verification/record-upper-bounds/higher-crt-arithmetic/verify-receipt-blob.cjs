"use strict";

function sha1Ascii(text) {
  const bytes = Array.from(text, character => {
    const value = character.charCodeAt(0);
    if (value > 127) throw new Error("the receipt checksum expects ASCII text");
    return value;
  });
  const bitLength = bytes.length * 8;
  bytes.push(128);
  while (bytes.length % 64 !== 56) bytes.push(0);
  const upperLength = Math.floor(bitLength / 4294967296);
  const lowerLength = bitLength >>> 0;
  for (const word of [upperLength, lowerLength]) {
    bytes.push((word >>> 24) & 255, (word >>> 16) & 255, (word >>> 8) & 255, word & 255);
  }
  let h0 = 0x67452301, h1 = 0xefcdab89, h2 = 0x98badcfe, h3 = 0x10325476, h4 = 0xc3d2e1f0;
  const rotate = (value, count) => ((value << count) | (value >>> (32-count))) >>> 0;
  for (let first = 0; first < bytes.length; first += 64) {
    const words = new Array(80);
    for (let index = 0; index < 16; index++) {
      const offset = first + 4*index;
      words[index] = ((bytes[offset] << 24) | (bytes[offset+1] << 16) |
        (bytes[offset+2] << 8) | bytes[offset+3]) >>> 0;
    }
    for (let index = 16; index < 80; index++) {
      words[index] = rotate(words[index-3] ^ words[index-8] ^ words[index-14] ^ words[index-16], 1);
    }
    let a = h0, b = h1, c = h2, d = h3, e = h4;
    for (let index = 0; index < 80; index++) {
      let selected, constant;
      if (index < 20) {
        selected = (b & c) | (~b & d);
        constant = 0x5a827999;
      } else if (index < 40) {
        selected = b ^ c ^ d;
        constant = 0x6ed9eba1;
      } else if (index < 60) {
        selected = (b & c) | (b & d) | (c & d);
        constant = 0x8f1bbcdc;
      } else {
        selected = b ^ c ^ d;
        constant = 0xca62c1d6;
      }
      const next = (rotate(a, 5) + selected + e + constant + words[index]) >>> 0;
      e = d; d = c; c = rotate(b, 30); b = a; a = next;
    }
    h0 = (h0+a) >>> 0; h1 = (h1+b) >>> 0; h2 = (h2+c) >>> 0;
    h3 = (h3+d) >>> 0; h4 = (h4+e) >>> 0;
  }
  return [h0,h1,h2,h3,h4].map(value => value.toString(16).padStart(8,"0")).join("");
}

function gitBlobSha1Ascii(content) {
  return sha1Ascii("blob " + content.length + "\0" + content);
}

if (require.main === module) {
  const fs = require("fs");
  console.log(gitBlobSha1Ascii(fs.readFileSync(process.argv[2], "utf8")));
}
module.exports = {sha1Ascii, gitBlobSha1Ascii};
