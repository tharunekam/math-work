import {readFileSync} from "node:fs";
import {solveAnchoredProfile} from "./replay-one-pair-at-51.mjs";
import {checkPaired67} from "./replay-side-111-partners.mjs";

const scales = Array.from({length:33}, (_,i) => i+1).filter(k => k !== 17);
const odd = scales.filter(k => k%2);
const oddIndex = new Map(odd.map((k,i) => [k,i]));
const allOdd = 2**odd.length-1;
// The low word covers scales 1 through 32; 17 is the sole omitted scale.
const lowWord = 0xfffeffff;

function encode(scalesOnBoard) {
  let low=0, oddMask=0, uses33=false;
  for (const k of scalesOnBoard) {
    if (k === 33) uses33 = true;
    else low |= 1 << (k-1);
    if (k%2) oddMask |= 1 << oddIndex.get(k);
  }
  return {low:low>>>0, oddMask, uses33, order:scalesOnBoard.length};
}

function decode(mask) {
  return scales.filter(k => ((mask >> BigInt(k-1)) & 1n) !== 0n);
}

function stripeBalances() {
  const sums = new Uint16Array(allOdd+1);
  const allowed = new Uint8Array(allOdd+1);
  const subsetSums = new Array(allOdd+1);
  subsetSums[0] = 1n;
  allowed[0] = 1;
  for (let mask=1; mask<=allOdd; mask++) {
    const bit = mask & -mask;
    const k = odd[31-Math.clz32(bit)];
    const before = mask^bit;
    sums[mask] = sums[before]+k;
    subsetSums[mask] = subsetSums[before] | (subsetSums[before] << BigInt(k));
    if (sums[mask]%2 === 0) {
      allowed[mask] = Number((subsetSums[mask] >> BigInt(sums[mask]/2)) & 1n);
    }
  }
  return allowed;
}

function visitHalf(tiles, target, visit) {
  const limit = 2**tiles.length;
  const squaredAreas = new Int32Array(limit);
  const orders = new Uint8Array(limit);
  for (let mask=0; mask<limit; mask++) {
    if (mask) {
      const bit = mask & -mask;
      const k = tiles[31-Math.clz32(bit)];
      squaredAreas[mask] = squaredAreas[mask^bit]+k*k;
      orders[mask] = orders[mask^bit]+1;
    }
    if (squaredAreas[mask] <= target) visit(mask,squaredAreas[mask],orders[mask]);
  }
}

function firstSquareCandidates(side, maxOrder, stripeOK) {
  const target = side*side/2;
  const fit = scales.filter(k => 2*k <= side);
  const cut = Math.floor(fit.length/2);
  const lower = fit.slice(0,cut), upper = fit.slice(cut);
  const byAreaOrder = new Map();
  visitHalf(upper,target,(mask,area,count) => {
    const key = area*32+count;
    if (!byAreaOrder.has(key)) byAreaOrder.set(key,[]);
    byAreaOrder.get(key).push(mask);
  });
  const result = [];
  visitHalf(lower,target,(low,area,count) => {
    for (let order=Math.max(11,count); order<=maxOrder; order++) {
      const key = (target-area)*32+(order-count);
      for (const high of byAreaOrder.get(key) ?? []) {
        const members = lower.filter((k,i) => low & (1<<i)).concat(upper.filter((k,i) => high & (1<<i)));
        const fields = encode(members);
        if (stripeOK[fields.oddMask]) result.push({...fields,members});
      }
    }
  });
  return result;
}

function partnerPool(input) {
  const [left,right] = input.sides;
  const exceptional = input.remainingExceptionalMasks.map(hex => encode(decode(BigInt("0x"+hex))));
  const minExceptional = exceptional.reduce((n,e) => Math.min(n,e.order),32);
  const maxOrder = scales.length-minExceptional-11;
  const stripeOK = stripeBalances();
  const candidates = firstSquareCandidates(left,maxOrder,stripeOK);
  const leftIds = new Map(), rightIds = new Map();
  const a = [], b = [], rows = [];
  let assignmentCount = 0;
  for (const e of exceptional) {
    const pairs = [];
    for (let i=0; i<candidates.length; i++) {
      const first = candidates[i];
      if (scales.length-e.order-first.order < 11) continue;
      if ((e.low & first.low) || (e.uses33 && first.uses33)) continue;
      if (!stripeOK[allOdd ^ e.oddMask ^ first.oddMask]) continue;
      const remainingLow = (lowWord ^ e.low ^ first.low) >>> 0;
      const key = remainingLow + (e.uses33 || first.uses33 ? 0 : 2**32);
      if (!leftIds.has(i)) {
        leftIds.set(i,a.length);
        a.push(first.members);
      }
      if (!rightIds.has(key)) {
        const rest = decode(BigInt(key));
        if (rest.some(k => 2*k>right)) throw Error("Unexpected right-side fit constraint");
        rightIds.set(key,b.length);
        b.push(rest);
      }
      pairs.push([leftIds.get(i),rightIds.get(key)]);
    }
    rows.push(pairs);
    assignmentCount += pairs.length;
  }
  if (assignmentCount !== input.balancedOrdinaryAssignmentPairs ||
      a.length !== input["distinctCandidateSide"+left] || b.length !== input["distinctCandidateSide"+right]) {
    throw Error("Ordinary assignment census mismatch");
  }
  return {a,b,rows};
}

const input = JSON.parse(readFileSync(new URL(process.argv[2],import.meta.url),"utf8"));
const pool = partnerPool(input);
const result = checkPaired67({solveAnchoredProfile},pool,input.sides.slice(0,2),input.ordinarySearchBudgets);
const remaining = result.rows.flatMap((pairs,i) => pairs.length ? [{
  index:i, exceptional:input.remainingExceptionalMasks[i], ordinary:pairs.map(([u,v])=>[pool.a[u],pool.b[v]])
}] : []);
const positive = result.placements.map((rows,axis) =>
  rows.map(([id,witness]) => ({scales:(axis ? pool.b : pool.a)[id], tiles:witness.tiles})));
console.log(JSON.stringify({stats:result.stats,remaining,positive},null,2));
