import {readFileSync,writeFileSync} from "node:fs";
import {checkBoard} from "../n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/verify-coordinates.mjs";
import {exportPrefixPacking} from "./emit-two-squares.mjs";

const [coordinates,destination] = process.argv.slice(2);
if (!coordinates || !destination) throw Error("Expected a full packing and the Lean output path");
const candidate = JSON.parse(readFileSync(coordinates,"utf8"));
if (![63,67].includes(candidate.prefix) || candidate.boards.length!==3) throw Error("Unexpected packing family");
const source = exportPrefixPacking(candidate.boards,candidate.sides,candidate.prefix,checkBoard);
writeFileSync(destination,source);
