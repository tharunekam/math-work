"use strict";
const fs = require("node:fs");
const path = require("node:path");
const {search, verify} = require("../n48-28-196/search_maxrects.cjs");
const {repair} = require("../n48-28-196/repair_maxrects.cjs");

function splitDominoes(pieces) {
  return pieces.flatMap(({k, x, y, width}) => {
    const a = 2 * k, x0 = 2 * x, y0 = 2 * y;
    return width === k ? [
      {k: a - 1, x: x0, y: y0, width: a, height: a - 1},
      {k: a, x: x0, y: y0 + a - 1, width: a, height: a + 1}
    ] : [
      {k: a - 1, x: x0, y: y0, width: a - 1, height: a},
      {k: a, x: x0 + a - 1, y: y0, width: a + 1, height: a}
    ];
  });
}

function checkCase(selected, result) {
  const boards = selected.firstBoards || [selected.first];
  const fixed = boards.map(board => board.tiles.map(([k, x, y, width, height]) =>
    ({k, x, y, width, height})));
  const fixedLabels = fixed.map(tiles => tiles.map(p => p.k));
  const allocation = [...fixedLabels.flat(), ...selected.residual].sort((a, b) => a - b);
  if (allocation.length !== selected.prefix || allocation.some((k, i) => k !== i + 1)) {
    throw Error("Fixed and residual inventories do not partition the domino prefix");
  }
  if (result.side !== selected.side || result.tiles.length !== selected.residual.length ||
      result.tiles.some((k, i) => k !== selected.residual[i])) {
    throw Error("Result inventories or board differ from the expected case");
  }
  const complete = result.status === "WITNESS";
  const rawLabels = labels => labels.flatMap(k => [2 * k - 1, 2 * k]);
  const rawFixed = fixed.map(splitDominoes);
  let firstCells = 0, rawFirstCells = 0;
  for (let i = 0; i < boards.length; i++) {
    firstCells += verify(fixedLabels[i], boards[i].side, fixed[i], true, "domino");
    rawFirstCells += verify(rawLabels(fixedLabels[i]), 2 * boards[i].side, rawFixed[i], true);
  }
  const secondCells = verify(selected.residual, selected.side, result.pieces, complete, "domino");
  if (secondCells !== result.area) throw Error("Reported area differs from rectangle coordinates");
  const rawSecond = splitDominoes(result.pieces);
  const rawSecondCells = verify(rawLabels(selected.residual), 2 * selected.side, rawSecond, complete);
  if (rawFirstCells + rawSecondCells !== 4 * (firstCells + secondCells)) {
    throw Error("Splitting the doubled dominoes changed total area");
  }
  const missing = selected.residual.filter(k => !result.pieces.some(p => p.k === k));
  if (missing.length !== result.missing.length || missing.some((k, i) => k !== result.missing[i])) {
    throw Error("Reported missing labels differ from occupied coordinates");
  }
  return {first_cells: firstCells, second_cells: secondCells, raw_cells: rawFirstCells + rawSecondCells,
    raw_prefix: 2 * selected.prefix, raw_missing: rawLabels(missing),
    raw_sides: [...boards.map(board => 2 * board.side), 2 * selected.side],
    ...(complete ? {complete_oblong_placements: [...rawFixed, rawSecond]} : {})};
}

module.exports = {checkCase, splitDominoes};

if (require.main === module) {
  const [caseName, iterationsText, seedText, output, initialPath] = process.argv.slice(2);
  const iterations = Number(iterationsText), seed = Number(seedText);
  const cases = ["cases.json", "additional-cases.json", "multi-board-cases.json"].flatMap(filename =>
    JSON.parse(fs.readFileSync(path.join(__dirname, filename), "utf8")).cases);
  const selected = cases.find(item => item.name === caseName);
  if (!selected || !Number.isInteger(iterations) || iterations < 1 || !Number.isInteger(seed) || !output) {
    throw Error("Usage: node search_maxrects.cjs CASE_NAME ITERATIONS SEED OUTPUT [PRIOR_RECEIPT]");
  }
  let result;
  if (initialPath) {
    const initial = JSON.parse(fs.readFileSync(initialPath, "utf8"));
    const previous = (initial.results || [initial]).find(item => item.name === caseName);
    if (!previous) throw Error("Prior receipt does not contain the selected case");
    checkCase(selected, previous);
    result = repair(previous, iterations, seed, "domino");
  } else {
    result = search(selected.residual, selected.side, iterations, seed, null, "domino");
  }
  const report = {name: caseName, ...result, verification: checkCase(selected, result)};
  fs.writeFileSync(output, JSON.stringify(report, null, 2) + "\n");
  console.log(JSON.stringify({name: caseName, status: report.status, area: report.area,
    placed: report.pieces.length, missing: report.missing}));
}
