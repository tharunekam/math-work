import {generate} from "./generate23.mjs";
import {generateRank} from "../../../finset-package/portable-h1/left/reproduce.mjs";

function parity(w) {
  let x = w & 0x55555555;
  x = (x | (x >>> 1)) & 0x33333333;
  x = (x | (x >>> 2)) & 0x0f0f0f0f;
  x = (x | (x >>> 4)) & 0x00ff00ff;
  return (x | (x >>> 8)) & 65535;
}

const spreadByte = new Uint32Array(256);
for (let w = 0; w < 256; w++) {
  for (let j = 0; j < 8; j++) spreadByte[w] |= ((w >>> j) & 1) << (2*j);
}
function spread(w) {
  return BigInt(spreadByte[w & 255]) | (BigInt(spreadByte[(w >>> 8) & 255]) << 16n) |
    (BigInt(spreadByte[w >>> 16]) << 32n);
}

function forbidden(word) {
  let result = 0n;
  for (let d = 1n; d <= 29n; d++) {
    const after = word << d, before = word >> d, twiceAfter = after << d, twiceBefore = before >> d;
    result |= (after & twiceAfter & (twiceAfter << d)) | (before & twiceBefore & (twiceBefore >> d)) |
      (after & before & twiceBefore) | (after & twiceAfter & before);
  }
  return result;
}

function containsProgression(word) {
  for (let d = 1n; d <= 29n; d++) {
    const pair = word & (word >> d);
    if (pair & (pair >> (2n*d))) return true;
  }
  return false;
}

function traverse(words, cap, critical) {
  const stats = {words:0,nodes:0,leaves:0,nearBranches:0,farBranches:0,rootClosed:0,
    propagated:0,conflicts:0,validatedDeletions:0,maxDepth:0,maxNodes:0,fails:0};
  const full = (1n << 90n)-1n, nearMask = (1n << 22n)-1n, farMask = (1n << 23n)-1n;

  function cutoff(a, b) {
    if (cap[a]+cap[b] <= 19 || cap[a+((b&1)<<22)]+cap[b>>>1] <= 19) return true;
    return cap[parity(a)+(parity(b)<<11)]+cap[parity(a>>>1)+(parity(b>>>1)<<11)] <= 19;
  }

  // Each of the three partitions is independently sound. Each proposed bit is
  // rechecked by deleting precisely that bit and repeating the capacity cutoff.
  function forcedMove(a, b, on) {
    const c = a+((b&1)<<22), d = b>>>1;
    const e = parity(a)+(parity(b)<<11), f = parity(a>>>1)+(parity(b>>>1)<<11);
    const costs = [cap[a]+cap[b],cap[c]+cap[d],cap[e]+cap[f]];
    if (costs.some(x=>x<=19)) return true;
    let mask = 0n;
    if (costs[0] === 20) mask |= BigInt(critical[a]) | (BigInt(critical[b])<<22n);
    if (costs[1] === 20) mask |= BigInt(critical[c]) | (BigInt(critical[d])<<23n);
    if (costs[2] === 20) mask |= spread(critical[e]) | (spread(critical[f])<<1n);
    const addition = mask & ~(on>>45n);
    if (!addition) return false;
    let near = Number(addition & nearMask), far = Number(addition >> 22n);
    while (near) {
      const bit = near & -near; near ^= bit; stats.validatedDeletions++;
      if (!cutoff(a^bit,b)) throw Error("Suggested near site failed independent deletion check");
    }
    while (far) {
      const bit = far & -far; far ^= bit; stats.validatedDeletions++;
      if (!cutoff(a,b^bit)) throw Error("Suggested far site failed independent deletion check");
    }
    const physical = addition << 45n;
    if (containsProgression(on|physical)) { stats.conflicts++; return true; }
    stats.propagated++;
    return physical;
  }

  for (const left of words) {
    const word = BigInt(left), before = stats.nodes;
    function go(on, board, reflected, even, odd, depth) {
      stats.nodes++; stats.maxDepth = Math.max(stats.maxDepth,depth);
      if (depth > 45) throw Error("Physical right search exceeded its fuel");
      const near = Number((board>>45n)&nearMask), far = Number((board>>67n)&farMask);
      const result = forcedMove(near,far,on);
      if (result === true) {
        stats.leaves++;
        if (!depth) stats.rootClosed++;
        return true;
      }
      if (typeof result === "bigint") {
        let added = result;
        while (added) {
          const bit = added & -added; added ^= bit;
          const j = bit.toString(2).length-1, t = 89-j, planeBit = 1n<<BigInt(t>>>1);
          reflected |= 1n<<BigInt(t);
          if (t&1) odd |= planeBit; else even |= planeBit;
        }
        const joined = on | result;
        return go(joined,board & ~forbidden(joined),reflected,even,odd,depth+1);
      }
      let unknown = near & ~Number((on>>45n)&nearMask), offset = 45;
      if (unknown) stats.nearBranches++;
      else {
        unknown = far & ~Number((on>>67n)&farMask); offset = 67;
        if (!unknown) return false;
        stats.farBranches++;
      }
      const low = unknown & -unknown, j = offset+31-Math.clz32(low), bit = 1n<<BigInt(j);
      const t = 89-j, reflectedBit = 1n<<BigInt(t), halfBit = 1n<<BigInt(t>>>1);
      const banned = ((reflected>>BigInt(t+1)) & ((t&1?odd:even)>>BigInt((t>>>1)+1))) << BigInt(j+1);
      return go(on,board & ~bit,reflected,even,odd,depth+1) &&
        go(on|bit,board & ~banned,reflected|reflectedBit,t&1?even:even|halfBit,t&1?odd|halfBit:odd,depth+1);
    }
    let reflected=0n, even=0n, odd=0n;
    for (let j=0; j<45; j++) if (word & (1n<<BigInt(j))) {
      const t=89-j, bit=1n<<BigInt(t>>>1);
      reflected |= 1n<<BigInt(t);
      if (t&1) odd |= bit; else even |= bit;
    }
    if (!go(word,full & ~forbidden(word),reflected,even,odd,0)) stats.fails++;
    stats.words++; stats.maxNodes=Math.max(stats.maxNodes,stats.nodes-before);
  }
  return stats;
}

const expected = [3105228,17702400,29799843,22671397,8219949,927913,8115];
const input = process.argv.slice(2).map(Number);
const ranks = input.length ? input : [14,13,12,11,10,9,8];
if (ranks.some(k=>!Number.isInteger(k)||k<8||k>14) || new Set(ranks).size !== ranks.length) {
  throw Error("Expected distinct suffix ranks between 8 and 14");
}
const {cap,mandatory,deleted,marked} = generate();
console.log(JSON.stringify({width:23,checked_deletions:deleted,mandatory_marks:marked}));
for (const rank of ranks) {
  const words=[], left=generateRank(rank,words), stats=traverse(words,cap,mandatory);
  if (stats.fails || stats.nodes!==expected[rank-8]) throw Error("Unexpected right result for rank "+rank);
  console.log(JSON.stringify({rank,left,stats}));
}
