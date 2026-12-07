import { boundedRank, directRank, variableRank } from "./shared-fields.mjs";
let small = 0, large = 0;
for (let n = 0; n < 65536; n++) {
  for (let w = 0; w <= 16; w++) {
    const value = BigInt(n & ((1 << w) - 1));
    if (boundedRank(value,w) !== directRank(value)) throw Error("small mismatch "+n+"/"+w);
    small++;
  }
}
let state = 0x6b7e3a19;
function nextWord() {
  state ^= state << 13;
  state ^= state >>> 17;
  state ^= state << 5;
  return state >>> 0;
}
for (const w of [0,1,7,8,15,16,17,31,32,33,63,64,65,127,128,129,255,256,257,1023,4096,16384,32767,65518,65519,65520,65521,65535,65536,131039,131040,131041,524287]) {
  const mask = (1n << BigInt(w)) - 1n;
  for (let k = 0; k < 11; k++) {
    let bits = k === 0 ? 0n : k === 1 ? mask : k === 2 ? (w ? 1n << BigInt(w - 1) : 0n) : k === 3 ? 1n & mask : 0n;
    if (k >= 4) {
      let hex = "";
      for (let i = 0; i < w; i += 32) hex += nextWord().toString(16).padStart(8,"0");
      bits = BigInt("0x"+(hex||"0")) & mask;
    }
    if (boundedRank(bits,w) !== directRank(bits) || variableRank(bits,w) !== directRank(bits)) throw Error("large mismatch "+w+"/"+k);
    large++;
  }
}
console.log(JSON.stringify({small,large}));
