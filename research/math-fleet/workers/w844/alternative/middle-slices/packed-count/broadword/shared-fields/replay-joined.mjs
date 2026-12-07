import { readFileSync } from "node:fs";
import { lowerBound, prepare, rankSlice } from "../../../replay.mjs";
import { boundedRank, variableRank } from "./shared-fields.mjs";

// Extract exactly one [lo, hi) slice from the odd-prime sieve bit vector.
function integerSlice(words, lo, hi) {
  if (lo === hi) return 0n;
  const first = lo >>> 5;
  const after = Math.ceil(hi / 32);
  const digits = [];
  for (let j = after - 1; j >= first; j--) {
    digits.push(words[j].toString(16).padStart(8, "0"));
  }
  const data = BigInt("0x"+digits.join("")) >> BigInt(lo - 32 * first);
  return data & ((1n << BigInt(hi - lo)) - 1n);
}

function verifyWindow(rows, pre) {
  let slices = 0, positiveWidth = 0, maskSlices = 0, operandSlices = 0;
  const verified = [];
  for (const {end, length: size, blocks, delta} of rows) {
    let signed = 0, rowSlices = 0;
    for (let b = 0; b < blocks; b++) {
      const offset = end - size * (blocks-b);
      const firstOdd = 2 * offset + 1;
      const words = new Uint32Array(Math.ceil(size/32)).fill(0xffffffff);
      words[words.length-1] >>>= (32-size%32)%32;
      function checked(lo, hi) {
        if (lo > hi || hi > size) throw Error("invalid rank on "+[end,offset,lo,hi]);
        const width = hi-lo, value = integerSlice(words,lo,hi);
        const reference = rankSlice(words,lo,hi);
        if (boundedRank(value,width) !== reference || variableRank(value,width) !== reference) {
          throw Error("population mismatch "+[end,offset,lo,hi]);
        }
        positiveWidth += Number(width > 0);
        maskSlices++;
        rowSlices++;
        return reference;
      }
      for (const {p,w,a,positive,negative} of pre.primes) {
        if (Math.floor(w/firstOdd) <= p) break;
        if (p >= 17) {
          const cut = y => Math.max(a,Math.min(pre.y+1,Math.floor(w/(2*y+1))+1));
          const u = cut(offset+size), v = cut(offset);
          function cutRank(indices, tailLookup) {
            const first = lowerBound(indices,a), after = lowerBound(indices,u);
            const count = after - first;
            if (count === 0 || tailLookup) return count;
            let bits = 0n;
            for (let index=first; index<after; index++) {
              bits |= 1n << BigInt(indices[index] - a);
            }
            if (boundedRank(bits,u-a)!==count || variableRank(bits,u-a)!==count) {
              throw Error("operand population mismatch "+[end,offset,p,a,u]);
            }
            rowSlices++;
            positiveWidth++;
            operandSlices++;
            return count;
          }
          const whole = cutRank(positive,false) - cutRank(negative,p>=173);
          const loP=lowerBound(positive,u), loN=lowerBound(negative,u);
          let hiP=lowerBound(positive,v)-1, hiN=lowerBound(negative,v)-1;
          const point = index => Math.floor((Math.floor(w/index)+1)/2)-offset;
          let value = 0, here = 0, active = whole + hiP-loP - hiN+loN;
          function advance(next) {
            if (active && next!==here) value += active*checked(here,next);
            here=next;
          }
          while (hiP>=loP || hiN>=loN) {
            const pp=hiP>=loP ? point(positive[hiP]) : Infinity;
            const pn=hiN>=loN ? point(negative[hiN]) : Infinity;
            if (pp<=pn) { advance(pp); active--; hiP--; }
            else { advance(pn); active++; hiN--; }
          }
          if (active!==whole) throw Error("event mass mismatch");
          advance(size);
          signed += value;
        }
        const start = ((p-firstOdd%p)*((p+1)/2))%p;
        for (let i=start; i<size; i+=p) words[i>>>5] &= ~(1<<(i&31));
      }
    }
    if (signed !== delta) throw Error("checkpoint mismatch at "+end);
    slices += rowSlices;
    verified.push({end,blocks,size,slices:rowSlices,signed});
  }
  return {slices,positiveWidth,maskSlices,operandSlices,total:verified.reduce((v,r)=>v+r.signed,0),rows:verified};
}

const points = JSON.parse(readFileSync(new URL("../../../checkpoints.json",import.meta.url),"utf8"));
const pre = prepare(4);
console.log(JSON.stringify([verifyWindow(points[4].slice(0,30),pre),verifyWindow(points[4].slice(30,61),pre)],null,2));
