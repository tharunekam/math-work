/** Enumerate the 40-point four-term-progression-free boards with a specified denser half.
 * Run with Node.js, for example `node equality.mjs 21`. Coordinates are 0 through 89.
 * The left generator uses the physical AP rows. The right traversal emits each subset
 * of the required size once, and each output receives a direct 29-difference check.
 */
import {createHash} from "node:crypto";

import {orderedLeft, cap23} from "./physical.mjs";

import {enumerateRight} from "./right.mjs";

const population = Number(process.argv[2]), goal = 40-population;
const {catalog,leftHash,size:pos}=orderedLeft(population);
const capacity=cap23(), boards=[], ranges=[];
for (let start=0; start<pos; start+=65536) {
  const stop=Math.min(start+65536,pos);
  const {masks,...counts}=enumerateRight(catalog.subarray(start,stop),capacity,goal);
  boards.push(...masks);
  ranges.push({start,stop,...counts,attainers:masks.length});
}
if (new Set(boards).size!==boards.length) throw Error("Duplicate 90-site board");
boards.sort((a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0);
const boardDigest=createHash("sha256");
for (const board of boards) boardDigest.update(board+"\n");
const result={left_population:population,right_population:goal,left_words:pos,left_u64le_sha256:leftHash,
  attainers:boards.length,sorted_decimal_lines_sha256:boardDigest.digest("hex"),ranges,boards};
console.log(JSON.stringify(result,null,2));
