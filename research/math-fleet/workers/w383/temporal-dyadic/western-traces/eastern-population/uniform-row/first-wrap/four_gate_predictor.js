"use strict";

const oneContexts = new Set([
  "1000000", "0000100", "1000100", "0010100", "0110100", "1110100",
  "0010010", "1010010", "0001010", "0101010", "1111111"
]);

function westToEast(word, width) {
  return Array.from({length: width}, (_, i) => (word >> i) & 1).join("");
}

function marked(word) {
  const mask = (1 << 17) - 1;
  let a = 0, b = word, markedSites = 0;
  for (let time = 1; time <= 12; time++) {
    a = (a ^ ((a | b) << 1)) & mask;
    b = (b ^ (a | (b << 1))) & mask;
    if (time % 4 === 0) markedSites |= a;
  }
  return markedSites;
}

const domains = new Set();
const admitted = [0, 0];
for (let word = 0; word < 1 << 17; word++) {
  if ((marked(word) & (31 << 12)) !== 0) continue;
  const before = westToEast((word >> 4) & 127, 7);
  const bit = (word >> 11) & 1;
  if (Number(oneContexts.has(before)) !== bit) throw new Error(before);
  domains.add(before);
  admitted[bit]++;
}
const weaker = ["00010101010010000", "00010101010101000"];
for (const text of weaker) {
  const word = parseInt(text.split("").reverse().join(""), 2);
  if ((marked(word) & (15 << 12)) !== 0) throw new Error(text);
}
if (weaker[0].slice(0,11) !== weaker[1].slice(0,11) || weaker[0][11] === weaker[1][11]) {
  throw new Error("Weaker tests did not witness an ambiguity");
}
if (domains.size !== 24 || admitted.join() !== "296,138") throw new Error("Count mismatch");
console.log(JSON.stringify({inputs: 1 << 17, contexts: domains.size, admitted, weaker}));
