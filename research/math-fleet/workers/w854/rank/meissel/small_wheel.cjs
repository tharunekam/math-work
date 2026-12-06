"use strict";

const BOUND = 710000;
const FLAG_LIMIT = 8 * (Math.floor(BOUND / 30) + 2);
const OFFSET_COUNT = Math.ceil(FLAG_LIMIT / 128);
const PACKET_COUNT = Math.ceil(FLAG_LIMIT / 2048);

function balancedPackets(packets, lo, hi) {
  if (hi - lo === 1) return packets[lo];
  const mid = Math.floor((hi + lo) / 2);
  return "(if i < " + mid + " then " + balancedPackets(packets, lo, mid)
    + " else " + balancedPackets(packets, mid, hi) + ")";
}

function verifyGroup(test, shortName, finalName, count, chunk) {
  const definitions = [];
  function join(lo, hi) {
    const length = hi - lo;
    if (length <= chunk) {
      const name = shortName + lo;
      definitions.push("private def " + name + " : PLift (good " + test + " " + lo + " " + length
        + ") := ⟨by unfold good; decide +kernel⟩");
      return name + ".down";
    }
    const mid = Math.floor((lo + hi) / 2);
    return "(join_good " + test + " " + lo + " " + (mid - lo) + " " + (hi - mid)
      + " " + join(lo, mid) + " " + join(mid, hi) + ")";
  }
  const term = join(0, count);
  definitions.push("private theorem " + finalName + " : good " + test + " 0 " + count + " := " + term);
  return definitions.join("\n");
}

function render(donor) {
  const start = donor.indexOf("namespace MSLReuse_ColtonSieve");
  const end = donor.indexOf("end WheelTableA10425", start);
  if (start < 0 || end < 0) throw Error("Missing prime-mask or wheel theorems in #125387");
  const prefix = donor.slice(start, end + "end WheelTableA10425".length);
  const packetLine = prefix.match(/^private def packet \(i : ℕ\) : ℕ := .*$/m);
  const packets = packetLine && packetLine[0].match(/0x[0-9a-f]+/gi);
  if (!packets || packets.length !== 622) throw Error("Expected 622 donor packets");
  let source = prefix.replace(packetLine[0], "private def packet (i : ℕ) : ℕ := " + balancedPackets(packets, 0, PACKET_COUNT));
  const first = source.indexOf("private def p0 : PLift (good checkPacket");
  const after = source.indexOf("\nend\n", first);
  if (first < 0 || after < 0) throw Error("Missing donor range checks");
  const checks = verifyGroup("checkPacket", "p", "packets_ok", PACKET_COUNT, 16) + "\n"
    + verifyGroup("checkOffset", "o", "offsets_ok", OFFSET_COUNT, 256);
  source = source.slice(0, first) + checks + source.slice(after);
  source = source.replaceAll("4774224", String(BOUND)).replaceAll("1273136", String(FLAG_LIMIT))
    .replace("have hbound : i < 622", "have hbound : i < " + PACKET_COUNT)
    .replace("have hq : q < 9947", "have hq : q < " + OFFSET_COUNT);
  const header = "import Mathlib\n\n/-!\n# Exact prime counts through 710000\n\n"
    + "This prefix of the accepted wheel sieve in upstream PR #125387 uses its original\n"
    + "wheel words, offset encoding and correctness proofs. That submission credits\n"
    + "VestigeClub (#30900), Physbuzz (#9315), Daniel Veljjanoski, rleshner and Genbox.\n"
    + "The shortened range covers every lookup for the four A247824 forward slopes.\n-/\n\n";
  return {source: header + source + "\n", packets: packets.slice(0, PACKET_COUNT)};
}

function replay(data) {
  const packets = data.packets.map(BigInt), ceiling = 7680 * packets.length;
  const prime = new Uint8Array(ceiling + 1).fill(1);
  prime[0] = prime[1] = 0;
  for (let p = 2; p*p <= ceiling; p++) {
    if (prime[p]) for (let j = p*p; j <= ceiling; j += p) prime[j] = 0;
  }
  const residues = [1,7,11,13,17,19,23,29], words = [];
  let eligible = 0;
  for (const [index, packet] of packets.entries()) {
    const base = Number((packet >> 2048n) & ((1n << 20n) - 1n));
    if (base !== eligible) throw Error("Packet base " + index);
    for (let w = 0; w < 16; w++) {
      const offset = Number(packet >> BigInt(2068 + 10*w) & 1023n);
      if (base + offset !== eligible) throw Error("Word base " + w);
      const word = packet >> BigInt(128*w), prefix = [0];
      for (let b = 0; b < 128; b++) {
        const j = index*2048 + w*128 + b;
        const n = 30*Math.floor(j/8) + residues[j%8], flag = Number(word >> BigInt(b) & 1n);
        if (flag !== prime[n]) throw Error("Prime flag " + n);
        eligible += flag;
        prefix.push(prefix[b] + flag);
      }
      words.push({base: base + offset, prefix});
    }
  }
  const offsets = Array.from({length:30}, (_,n) => residues.filter(r => r<=n).length);
  const tiny = data.source.split("\n").find(l => l.startsWith("private def tinyPacket")).match(/0x[0-9a-f]+/gi).map(BigInt);
  let rank = 0;
  for (let n=0; n<=BOUND; n++) {
    rank += prime[n];
    const j = 8*Math.floor(n/30) + offsets[n%30], w = words[Math.floor(j/128)];
    if (w.base + w.prefix[j%128] + Number(n>=2) + Number(n>=3) + Number(n>=5) !== rank) throw Error("Rank " + n);
    if (n<3840 && Number(tiny[Math.floor(n/128)] >> BigInt(10*(n%128)) & 1023n) !== rank) throw Error("Tiny rank " + n);
  }
  return {inclusive:BOUND, ranks:BOUND+1, rank, packets:packets.length, words:words.length, prime_flags:128*words.length, tiny_ranks:3840};
}

module.exports = {render, replay};
if (require.main === module) {
  const fs = require("node:fs"), crypto = require("node:crypto"), input = fs.readFileSync(process.argv[2]);
  const blob = crypto.createHash("sha1").update("blob " + input.length + "\0").update(input).digest("hex");
  if (blob !== "9b8cfcbb02906c12a8b0a857bf51089d6a14823b") throw Error("Wrong donor");
  const data = render(input.toString("utf8"));
  const result = replay(data);
  fs.writeFileSync(process.argv[3], data.source);
  process.stdout.write(JSON.stringify(result) + "\n");
}
