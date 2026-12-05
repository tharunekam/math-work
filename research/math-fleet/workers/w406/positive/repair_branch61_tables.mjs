import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

// These 87 values were encountered while reconstructing and checking W114's
// seventeen Branch61Compact packets. A bit only chooses the pre-existing
// isCompSlow path. Its proper-divisor or Fermat test still decides the answer.
const observedComposites = [
  2212927n, 3126271n, 7349773n, 18401791n, 29683963n, 50014207n, 100040617n,
  140311711n, 147212287n, 148373503n, 174275743n, 200081407n, 295468801n, 297795583n,
  395633023n, 397036543n, 566472931n, 590829907n, 794071951n, 797506207n, 800227327n,
  940751743n, 949880263n, 1286459281n, 1821239743n, 1866804241n, 2248319263n, 2669263357n,
  3219270421n, 4412013511n, 6033403357n, 6330128383n, 7226052961n, 7492513843n, 7641199231n,
  7746629047n, 9455009791n, 9529440511n, 10291687423n, 10941702913n, 11114527441n, 11114527741n,
  11239370431n, 12660256423n, 12705151231n, 12705153151n, 12805210111n, 12877081687n, 13030841983n,
  13615093783n, 15317860351n, 18909494143n, 19058767423n, 24359879281n, 30635694367n, 32612899063n,
  37815160351n, 41166695377n, 44458109767n, 50820612607n, 51220437451n, 51220796383n, 54041629183n,
  72508509313n, 84748270423n, 145017110527n, 150747219967n, 152452145023n, 301453962751n, 309069833287n,
  490171109887n, 605043296863n, 819532742143n, 966592045303n, 1133170881943n, 1205815851007n, 1355972326783n,
  2182267963417n, 2845319101951n, 10538668185607n, 20864102586751n, 22440328235671n, 30930744132103n, 30930945449983n,
  83456410347007n, 264734324242753n, 2526025790326783n,
];

const tables = [
  { name: "w47BloomA", modulus: 32611n,
    before: "8e42286098192a3c3182cf63e6caa933d6dca66ade27c4d23b5b7675a826e760",
    after: "666b7e67902d00a67c55f30bd5351b2ada7a77b47ff6a44bbf1296b2ff269f75" },
  { name: "w47BloomB", modulus: 32423n,
    before: "0bbf635c7998739ab15221c6faa263a7e0d2c7ed767e3f797fa9d6ac826c1d09",
    after: "4f8a195b35802b1b0679dfd20fd29e07ece80b8a82120cdb2af6a0c99ea6207a" },
];

function sha256(value) {
  return createHash("sha256").update(value).digest("hex");
}

export function repairBranch61Tables(source) {
  let result = source;
  for (const table of tables) {
    const header = "private def " + table.name + " : Array ℕ := #[";
    const offset = result.indexOf(header);
    if (offset < 0 || result.indexOf(header, offset + 1) >= 0) {
      throw new Error("Expected the unique W114 table " + table.name);
    }
    const begin = offset + header.length;
    const end = result.indexOf("]", begin);
    const original = result.slice(begin, end);
    if (sha256(original) === table.after) continue;
    if (sha256(original) !== table.before) throw new Error("Unexpected source of " + table.name);
    const words = original.match(/0x[0-9a-f]+|\d+/g).map(BigInt);
    for (const q of observedComposites) {
      const residue = q % table.modulus;
      const index = Number(residue / 128n);
      words[index] |= 1n << (residue % 128n);
    }
    let index = 0;
    const repaired = original.replace(/0x[0-9a-f]+|\d+/g, token => {
      const value = words[index++];
      return value === BigInt(token) ? token : "0x" + value.toString(16);
    });
    if (sha256(repaired) !== table.after) throw new Error("Unexpected output for " + table.name);
    result = result.slice(0, begin) + repaired + result.slice(end);
  }
  return result;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [input, output] = process.argv.slice(2);
  if (!input || !output) throw new Error("Expected input and output Lean source paths");
  writeFileSync(output, repairBranch61Tables(readFileSync(input, "utf8")));
}
