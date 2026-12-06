import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {improveBoard} from "../n51-diagonal/guided_oblong_coordinates.mjs";
import support from "./search_maxrects.cjs";

const [input, caseName, stepsText, seedText, output] = process.argv.slice(2);
const steps = Number(stepsText), seed = Number(seedText);
if (!input || !caseName || !Number.isInteger(steps) || steps < 0 || !Number.isInteger(seed) || !output) {
  throw Error("Usage: node guided_repair.mjs INPUT CASE_NAME STEPS SEED OUTPUT");
}
const dir = path.dirname(fileURLToPath(import.meta.url));
const cases = ["cases.json", "additional-cases.json"].flatMap(filename =>
  JSON.parse(fs.readFileSync(path.join(dir, filename), "utf8")).cases);
const selected = cases.find(c => c.name === caseName);
const history = JSON.parse(fs.readFileSync(input, "utf8"));
const initial = (history.results || [history]).find(r => r.name === caseName);
if (!selected || !initial) throw Error("Case or initial layout missing");
support.checkCase(selected, initial);
const opts = {tileKind:"domino", rotateLargest:true, seed, steps, restartAfter:350,
  mode:"events", mustMove:true};
const start = initial.pieces.map(({k,x,y,width,height}) => [k,x,y,width,height]);
const result = improveBoard(initial.side, initial.tiles, start, opts);
const pieces = result.safeTiles.map(([k,x,y,width,height]) => ({k,x,y,width,height}));
const row = {name:caseName, side:initial.side, tiles:initial.tiles,
  status:result.bestOverlap === 0 ? "WITNESS" : "PARTIAL", area:result.safeArea, pieces,
  missing:initial.tiles.filter(k => !pieces.some(p => p.k === k)), opts,
  best_all_tiles:result.bestAll, best_overlap:result.bestOverlap, empty_cells:result.vacantArea,
  best_at:result.bestAt};
row.verification = support.checkCase(selected, row);
fs.writeFileSync(output, JSON.stringify(row, null, 2) + "\n");
