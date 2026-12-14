/* Offline byte helpers for sess-20261214-0559-b74a.
 * No filesystem, network, Node, crypto, TextEncoder, TextDecoder, or atob.
 * Evaluate this reviewed expression to obtain the helper object.
 * Hash block algorithms preserve the earlier native-fixture-validated core.
 * Inputs to byte operations must be Uint8Array; text decoders are strict.
 */
(function () {
"use strict";
function bytes(value) {
  if (!(value instanceof Uint8Array)) throw new TypeError("Expected Uint8Array");
  return value;
}
function encodeUTF8(text) {
  if (typeof text !== "string") throw new TypeError("Expected string");
  let size = 0;
  for (let i = 0; i < text.length; i++) {
    let c = text.charCodeAt(i);
    if (c >= 0xd800 && c <= 0xdbff) {
      const d = text.charCodeAt(++i);
      if (!(d >= 0xdc00 && d <= 0xdfff)) throw new RangeError("Unpaired UTF-16 surrogate");
      c = 0x10000 + ((c - 0xd800) << 10) + d - 0xdc00;
    } else if (c >= 0xdc00 && c <= 0xdfff) throw new RangeError("Unpaired UTF-16 surrogate");
    size += c < 0x80 ? 1 : c < 0x800 ? 2 : c < 0x10000 ? 3 : 4;
  }
  const out = new Uint8Array(size);
  let j = 0;
  for (let i = 0; i < text.length; i++) {
    let c = text.charCodeAt(i);
    if (c >= 0xd800 && c <= 0xdbff) c = 0x10000 + ((c - 0xd800) << 10) + text.charCodeAt(++i) - 0xdc00;
    if (c < 0x80) out[j++] = c;
    else if (c < 0x800) {
      out[j++] = 0xc0 | (c >>> 6); out[j++] = 0x80 | (c & 63);
    } else if (c < 0x10000) {
      out[j++] = 0xe0 | (c >>> 12); out[j++] = 0x80 | ((c >>> 6) & 63); out[j++] = 0x80 | (c & 63);
    } else {
      out[j++] = 0xf0 | (c >>> 18); out[j++] = 0x80 | ((c >>> 12) & 63);
      out[j++] = 0x80 | ((c >>> 6) & 63); out[j++] = 0x80 | (c & 63);
    }
  }
  return out;
}
function decodeUTF8(input) {
  const data = bytes(input), parts = [];
  let units = [];
  for (let i = 0; i < data.length;) {
    const first = data[i++];
    let c, count, minimum;
    if (first < 0x80) { c = first; count = 0; minimum = 0; }
    else if (first >= 0xc2 && first <= 0xdf) { c = first & 31; count = 1; minimum = 0x80; }
    else if (first >= 0xe0 && first <= 0xef) { c = first & 15; count = 2; minimum = 0x800; }
    else if (first >= 0xf0 && first <= 0xf4) { c = first & 7; count = 3; minimum = 0x10000; }
    else throw new RangeError("Invalid UTF-8 leading byte");
    if (i + count > data.length) throw new RangeError("Truncated UTF-8 sequence");
    for (let k = 0; k < count; k++) {
      const next = data[i++];
      if ((next & 0xc0) !== 0x80) throw new RangeError("Invalid UTF-8 continuation");
      c = (c << 6) | (next & 63);
    }
    if (c < minimum || c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff))
      throw new RangeError("Invalid UTF-8 scalar");
    if (c < 0x10000) units.push(c);
    else { c -= 0x10000; units.push(0xd800 | (c >>> 10), 0xdc00 | (c & 1023)); }
    if (units.length >= 8192) { parts.push(String.fromCharCode(...units)); units = []; }
  }
  if (units.length) parts.push(String.fromCharCode(...units));
  return parts.join("");
}
function base64Digit(code) {
  if (code >= 65 && code <= 90) return code - 65;
  if (code >= 97 && code <= 122) return code - 71;
  if (code >= 48 && code <= 57) return code + 4;
  if (code === 43) return 62;
  if (code === 47) return 63;
  throw new RangeError("Invalid standard base64 character");
}
function decodeBase64Strict(text) {
  if (typeof text !== "string") throw new TypeError("Expected string");
  if (text.length % 4 !== 0) throw new RangeError("Base64 length must be a multiple of four");
  const padding = text.endsWith("==") ? 2 : text.endsWith("=") ? 1 : 0;
  const useful = text.length - padding;
  const out = new Uint8Array(text.length / 4 * 3 - padding);
  let j = 0;
  for (let i = 0; i < text.length; i += 4) {
    const a = base64Digit(text.charCodeAt(i));
    const b = base64Digit(text.charCodeAt(i + 1));
    const c = i + 2 < useful ? base64Digit(text.charCodeAt(i + 2)) : 0;
    const d = i + 3 < useful ? base64Digit(text.charCodeAt(i + 3)) : 0;
    if (i + 4 === text.length && ((padding === 2 && (b & 15)) || (padding === 1 && (c & 3))))
      throw new RangeError("Noncanonical base64 padding bits");
    out[j++] = (a << 2) | (b >>> 4);
    if (i + 2 < useful) out[j++] = (b << 4) | (c >>> 2);
    if (i + 3 < useful) out[j++] = (c << 6) | d;
  }
  return out;
}
function padded(input) {
  const b = bytes(input), bitLength = b.length * 8;
  if (!Number.isSafeInteger(bitLength)) throw new RangeError("Hash input is too large");
  const length = Math.ceil((b.length + 9) / 64) * 64;
  const out = new Uint8Array(length);
  out.set(b); out[b.length] = 0x80;
  const high = Math.floor(bitLength / 4294967296), low = bitLength >>> 0;
  for (let j = 0; j < 4; j++) {
    out[length - 8 + j] = (high >>> ((3 - j) * 8)) & 255;
    out[length - 4 + j] = (low >>> ((3 - j) * 8)) & 255;
  }
  return out;
}
function hex(a){return a.map(n=>(n>>>0).toString(16).padStart(8,"0")).join("");}
function rol(n,b){return ((n<<b)|(n>>>(32-b)))>>>0;}
function ror(n,b){return ((n>>>b)|(n<<(32-b)))>>>0;}
function sha1(b){const a=padded(b),H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
for(let o=0;o<a.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=((a[o+j*4]<<24)|(a[o+j*4+1]<<16)|(a[o+j*4+2]<<8)|a[o+j*4+3])>>>0;for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);
let [A,B,C,D,E]=H;for(let j=0;j<80;j++){let f,k;if(j<20){f=(B&C)|((~B)&D);k=0x5a827999;}else if(j<40){f=B^C^D;k=0x6ed9eba1;}else if(j<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[j])>>>0;E=D;D=C;C=rol(B,30);B=A;A=t;}
[A,B,C,D,E].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}return hex(H);}
function sha256(b){const a=padded(b),H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
for(let o=0;o<a.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=((a[o+j*4]<<24)|(a[o+j*4+1]<<16)|(a[o+j*4+2]<<8)|a[o+j*4+3])>>>0;for(let j=16;j<64;j++){const s0=ror(w[j-15],7)^ror(w[j-15],18)^(w[j-15]>>>3),s1=ror(w[j-2],17)^ror(w[j-2],19)^(w[j-2]>>>10);w[j]=(w[j-16]+s0+w[j-7]+s1)>>>0;}
let [A,B,C,D,E,F,G,J]=H;for(let j=0;j<64;j++){const S1=ror(E,6)^ror(E,11)^ror(E,25),ch=(E&F)^((~E)&G),t1=(J+S1+ch+K[j]+w[j])>>>0,S0=ror(A,2)^ror(A,13)^ror(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)>>>0;J=G;G=F;F=E;E=(D+t1)>>>0;D=C;C=B;B=A;A=(t1+t2)>>>0;}
[A,B,C,D,E,F,G,J].forEach((x,i)=>H[i]=(H[i]+x)>>>0);}return hex(H);}
function gitBlobSHA1(input) {
  const data = bytes(input), header = encodeUTF8("blob " + data.length + "\0");
  const joined = new Uint8Array(header.length + data.length);
  joined.set(header); joined.set(data, header.length);
  return sha1(joined);
}
function bindUTF8(text) {
  const data = encodeUTF8(text);
  return {bytes: data.length, sha256: sha256(data), git_blob: gitBlobSHA1(data)};
}
return Object.freeze({encodeUTF8, decodeUTF8, decodeBase64Strict, sha1, sha256, gitBlobSHA1, bindUTF8,
  utf8: encodeUTF8, bind: bindUTF8});
})()
