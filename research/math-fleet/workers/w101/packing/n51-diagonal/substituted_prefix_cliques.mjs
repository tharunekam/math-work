// Run with Node 18+ and the pinned worker's r121/finite-square-inventory-masks.json.
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";

const maxLabel = 96;
const maxResidual = 30;
const catalogue = JSON.parse(readFileSync(process.argv[2], "utf8"));
const compressed = Buffer.from(catalogue.gzip_base64, "base64");
if (createHash("sha256").update(compressed).digest("hex") !== catalogue.compressed_sha256)
  throw new Error("Atlas checksum mismatch");
const inventories = new Set();
let mask = 0n, delta = 0n, shift = 0n;
for (const byte of gunzipSync(compressed)) {
  delta |= BigInt(byte & 127) << shift;
  if (byte & 128) {
    shift += 7n;
    continue;
  }
  mask += delta;
  inventories.add(mask.toString(16));
  delta = shift = 0n;
}
if (inventories.size !== 40299 || shift !== 0n) throw new Error("Bad atlas length");
const extraInventories = ["4b000db08d78f","201330f5bdff7","5007803b3fe5e","64e24025fdfb","49418072c1deb","4d930027f2a2","4d930027d5f6","16d803ae852d","500b60197abf6","26d8035e852d","4941807491ef2","20db10007b8fd","106c904f58459","16d8038cfdc3","4a1180b469965","1064906f5fd7f","4d930017b7be","106c9056d8455","4a1180b459aa5","106c900f9cffb","4a2180b169967","4a1180b1ac379","106c903ad8457","106c9056d882d","106c905698dfd","4a2180b239aa5","4d93001baf7f","106c9016ddbef","106c90567833e","106c903ad882f","4a2180b265963","106c903a98dff","4a2180b255aa3","4a2180b2658de","106c905658fb7","4f36b5ffddeba","4f36b5ffddde7","7e23e7f681ff6","c000ff0ff","c30ff0cf3f","330cc30c33fc","ccf0f03c3c","c03c3ccf03c","3fffc0c0cc","4b0005b1afaf7","39a110935ff3","48583030db0bf","485830315a87f","485830303ebfb","4858303152edf","485820327feff","74db37e75dfbf","7b4b99e3dffed"];
for (const value of extraInventories) inventories.add(value);

const symbolicInputs=["15bb","4dd3","119d3","71e3","161e3","1fd","5bd","a9d5","265c5","8c5c5","23b9","1007a19","200ec19","a8749","261709","8c1709","107b1","20ed1","114791","8a1c91","8a2711","1143311","2285511","10c3611","4183611","2185a11","8305a11","1141e21","8a07221","8a09c21","1140cc21","22815421","10c0d821","4180d821","21816821","83016821","41415841","82826841","105032841","20a054841","414056081","82809a081","9fe","17e","237e","22b66","455a6","107c6","452646","22af2","1cf2","58f2","8a1b12","1142d12","8a06c22","1140b422","8281a842","10502c842","20a053042","414095042","82806a082","20e7c","1070ec","1051310c","1502e0c","4c0740c","1180740c","11f4","21cf4","834f4","5574","133a4","463a4","82a3c4","1321e8","4621e8","1007368","200e568","8038a68","2193a8","8313a8","545c8","8191648","20311648","4510788","8288e88","130e88","460e88","202885908","200e0b30","401c0d30","8a006c030","4320790","10620790","228d90","40070d90","800e1590","200382990","8190e90","20310e90","451690","201905910","803105910","4509910","105101e10","202883a10","2283620","4505a20","45026420","414098840","4140262080","10050200198100"];
for(const x of [...symbolicInputs,...["10500ca081","20a0152081","10500b2082","20a014c082","11400b4030","2018416220"]])inventories.add(x);
const newHex=new Set(),recipes={};
for(const src of inventories){
 const m=BigInt("0x"+src);
 for(const [outer,last] of [[4,3],[15,8],[55,20]]){
  const bit=1n<<BigInt(outer-1), full=(1n<<BigInt(last))-1n;
  if(!(m&bit)||(m&full))continue;
  const expanded=((m^bit)|full).toString(16);
  if(!inventories.has(expanded)){newHex.add(expanded);recipes[expanded]=[src,outer,last];}
 }
}
for(const m of newHex)inventories.add(m);
function decode(hex) {
  const mask = BigInt("0x" + hex);
  let count = 0, area = 0, minimum = 0, maximum = 0;
  for (let i = 1; i <= maxLabel; ++i) {
    if (!(mask & (1n << BigInt(i - 1)))) continue;
    count++;
    area += i * (i + 1);
    if (!minimum) minimum = i;
    maximum = i;
  }
  const side = Math.sqrt(area);
  if (!Number.isInteger(side)) throw new Error("Non-square inventory " + hex);
  return { hex, mask, count, side, area, minimum, maximum };
}
const boards = [...inventories].map(decode).sort((a, b) => a.minimum - b.minimum || a.maximum - b.maximum);
const words = [0, 1, 2].map(i => Int32Array.from(boards, b => Number((b.mask >> BigInt(32 * i)) & 0xffffffffn)));
function disjoint(i, j) {
  return !(words[0][i] & words[0][j]) && !(words[1][i] & words[1][j]) && !(words[2][i] & words[2][j]);
}
const cliqueCounts = Array(8).fill(0), prefixCovers = [], candidates = boards.length ? Array.from({length:8}, () => []) : [];
const seenResiduals = new Set();
function extend(path, compatible, area, count, maximum) {
  for (let p = 0; p < compatible.length; ++p) {
    const id = compatible[p], board = boards[id], chosen = [...path, id];
    const newArea = area + board.area, newCount = count + board.count;
    const newMaximum = Math.max(maximum, board.maximum), t = chosen.length;
    cliqueCounts[t]++;
    if (newCount === newMaximum) prefixCovers.push(chosen.map(i => boards[i].hex));
    for (let n = newMaximum; n <= Math.min(maxLabel, newCount + maxResidual); ++n) {
      const residualArea = n * (n + 1) * (n + 2) / 3 - newArea;
      if (residualArea < 16 * 16) continue;
      const side = Math.sqrt(residualArea);
      if (!Number.isInteger(side) || side % 2) continue;
      let residual = (1n << BigInt(n)) - 1n;
      for (const i of chosen) residual ^= boards[i].mask;
      if (residual.toString(2).length >= side) continue;
      const key = [n, t, residual.toString(16)].join("/");
      if (seenResiduals.has(key)) continue;
      seenResiduals.add(key);
      candidates[t].push([n, n - newCount, side, residual.toString(16),
        ...chosen.flatMap(i => [boards[i].side, boards[i].hex])]);
    }
    const next = [];
    for (let r = p + 1; r < compatible.length; ++r)
      if (disjoint(id, compatible[r])) next.push(compatible[r]);
    if (next.length) extend(chosen, next, newArea, newCount, newMaximum);
  }
}

for (let a=0;a<boards.length;a++){
 if(!newHex.has(boards[a].hex)) continue;
 const ids = [a,...boards.map((b,i)=>i).filter(i=>i!==a && disjoint(a,i) && (!newHex.has(boards[i].hex) || i>a))];
 // The first choice is forced to the new atlas anchor. Singletons also undergo the residual-area test.
 const chosen=boards[a];cliqueCounts[1]++;
 for(let n=chosen.maximum;n<=Math.min(maxLabel,chosen.count+maxResidual);n++){
  const residual=((1n<<BigInt(n))-1n)^chosen.mask;
  const side=Math.sqrt(n*(n+1)*(n+2)/3-chosen.area);
  if(Number.isInteger(side)&&side>=16&&side%2===0&&residual.toString(2).length<side){
   candidates[1].push([n,n-chosen.count,side,residual.toString(16),chosen.side,chosen.hex]);
  }
 }
 extend([a],ids.slice(1),chosen.area,chosen.count,chosen.maximum);
}
for (const group of candidates) group.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
console.log(JSON.stringify({recipes,vertexCount:boards.length,cliqueCounts,prefixCovers,candidates}));
