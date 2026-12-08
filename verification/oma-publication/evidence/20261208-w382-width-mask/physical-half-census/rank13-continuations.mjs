import { capacityOracles, fixedSuffixBoards, hittingBudget, progressionConstraints,
  proveOppositeBounds, suffixesOfRank } from "./continuation.mjs";

const rank = Number(process.argv[2]);
if (![21, 22].includes(rank)) throw Error("Pass the physical half rank, 21 or 22");
const tails = suffixesOfRank(13);
const induce = progressionConstraints();
const { upper } = capacityOracles();
const batch = rank === 21 ? 64 : 128;
const reports = [];
for (let offset = 0; offset < tails.length; offset += batch) {
  const shapes = tails.slice(offset, offset + batch);
  const boards = fixedSuffixBoards(rank, 13, shapes);
  reports.push(proveOppositeBounds(boards, rank, hittingBudget, induce, upper));
}
console.log(JSON.stringify(reports, null, 2));
