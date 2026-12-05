import { fileURLToPath } from "node:url";
import { eventsFrom } from "./rectangle_interval_squares.mjs";

// An interrupted row remains unresolved. The next bounded run searches later
// initial rows to diversify the constructive search.
export function searchRowPortfolio(side, mask, tileKind, nodeCap, rangeCount,
    firstRow = 0, onProgress = () => {}) {
  const results = [];
  const interruptedRows = [];
  let start = firstRow;
  for (let index = 0; index < rangeCount; index++) {
    const result = eventsFrom(side, side, mask, nodeCap, true, tileKind, start);
    results.push(result);
    onProgress(result);
    if (result.status === "witness" || result.rootEnumerationComplete) break;
    if (result.partialFirstRow === null) throw new Error("Expected an interrupted initial row");
    interruptedRows.push(result.partialFirstRow);
    start = result.partialFirstRow + 1;
  }
  return { side, mask, tileKind, nodeCap, requestedRanges: rangeCount, firstRow,
    interruptedRows, results };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [side, mask, kind, cap, ranges, first] = process.argv.slice(2);
  console.log(JSON.stringify(searchRowPortfolio(Number(side), mask, kind,
    Number(cap), Number(ranges), Number(first ?? 0))));
}
