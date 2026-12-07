import {readFileSync, writeFileSync} from "node:fs";
import {exportPrefixPacking} from "../../paired-dominoes/emit-two-squares.mjs";
import {checkBoard} from "../../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/verify-coordinates.mjs";

const [input, out] = process.argv.slice(2);
const candidate = JSON.parse(readFileSync(input,"utf8"));
if (candidate.prefix !== 39 || JSON.stringify(candidate.sides) !== "[58,134]") {
  throw Error("Expected the two-square N39 certificate");
}
const proof = exportPrefixPacking(candidate.boards,candidate.sides,39,checkBoard);
writeFileSync(out,proof);
