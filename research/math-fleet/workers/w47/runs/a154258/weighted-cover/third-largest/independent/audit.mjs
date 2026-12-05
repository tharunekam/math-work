// Compare negative finite-search verdicts with literal modular assignments.
// Run with Node next to independent.mjs.
import { readFileSync } from "node:fs";

const text = readFileSync(new URL("independent.mjs", import.meta.url), "utf8");
const marker = "if(process.argv[4]";
if (!text.includes(marker)) throw Error("unrecognized checker entry point");
const factory = Function(text.slice(0, text.indexOf(marker)) + "\nreturn solver(arithmetic(), true);");
const checker = factory();
let seed = 19247;
function random(limit) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor(seed / 0x100000000 * limit);
}
function groups(rows, size) {
  const masks = Array(size).fill(0n);
  const lists = Array.from({length:size}, () => []);
  rows.forEach((r, i) => { masks[r] |= 1n << BigInt(i); lists[r].push(i); });
  return { masks, lists };
}
function trial(n, ordinaryCount, h, k, planted) {
  const primeSizes = [3,5,7,11].slice(0,ordinaryCount);
  const unknownSizes = [6,7,9];
  const blockCount = 1 + random(4);
  const block = Array.from({length:n}, () => random(blockCount));
  const matrix = [...primeSizes, ...unknownSizes].map(q => Array.from({length:n}, () => random(q)));
  if (planted && ordinaryCount+h) {
    for (let i=0; i<n; i++) matrix[random(ordinaryCount+h)][i] = 0;
  }
  const built = matrix.map((r,j) => groups(r,[...primeSizes,...unknownSizes][j]));
  const ordinary = built.slice(0,ordinaryCount);
  const exceptional = built.slice(ordinaryCount);
  const free = 3 + random(5);
  const idx = Array.from({length:n}, () => []);
  const maxima = [];
  let groupN = 0;
  for (const {lists} of exceptional) {
    maxima.push(Math.max(...lists.map(g=>g.length)));
    for (const g of lists) if(g.length>free) {for (const i of g) idx[i].push(groupN); groupN++;}
  }
  maxima.sort((x,y)=>y-x);
  const budget=[0];
  for (const value of maxima) budget.push(budget.at(-1)+value);
  const data = {S:Array.from({length:n},(_,i)=>i),bid:block,ps:primeSizes,
    rr:matrix.slice(0,ordinaryCount),idx,groupN,budget,free};
  const production=checker.solve(data,k,h);
  const bmask=Array(blockCount).fill(0n);
  for (let i=0;i<n;i++) bmask[block[i]] |= 1n << BigInt(i);
  const complete = (1n<<BigInt(n))-1n;
  const maxLocal=2*(k-h);
  function finish(covered) {
    for (const m of bmask) {
      let left=m & ~covered;
      for(let i=0;i<maxLocal&&left;i++) left&=left-1n;
      if(left)return false;
    }
    return true;
  }
  function chooseException(q,left,covered) {
    if(!left)return finish(covered);
    for(let j=q;j<=exceptional.length-left;j++) {
      for(const mask of exceptional[j].masks) if(chooseException(j+1,left-1,covered|mask)) return true;
    }
    return false;
  }
  function chooseOrdinary(j,covered) {
    if(covered===complete)return true;
    if(j===ordinary.length)return chooseException(0,h,covered);
    for(const mask of ordinary[j].masks) if(chooseOrdinary(j+1,covered|mask)) return true;
    return false;
  }
  const literal=chooseOrdinary(0,0n);
  if(literal && !production.cover)throw Error("a literal cover was wrongly excluded");
  if(!k && literal!==production.cover)throw Error("exact ordinary search disagrees");
  return {literal,production:production.cover,depth:production.maxDepth};
}
const result={trials:0,small:0,medium:0,literal_covers:0,literal_infeasible:0,
  sound_negative_verdicts:0,conservative_positives:0,medium_depth_at_least_two:0};
for(let index=0; index<620; index++){
  const small=index<500;
  const n=small?9+random(28):155+random(100);
  const m=1+random(small?4:3);
  const k=random(4),h=random(k+1);
  const r=trial(n,m,h,k,index%4===0);
  result.trials++;result[small?"small":"medium"]++;
  result[r.literal?"literal_covers":"literal_infeasible"]++;
  if(!r.production)result.sound_negative_verdicts++;
  if(r.production&&!r.literal)result.conservative_positives++;
  if(!small&&r.depth>=2)result.medium_depth_at_least_two++;
}
if (!result.literal_covers || !result.sound_negative_verdicts || !result.medium_depth_at_least_two)
  throw Error("validation cases did not exercise the required outcomes");
console.log(JSON.stringify(result,null,2));
