/**
 * Necessary color conditions for a square tiled by oblongs of sizes k by k+1.
 * The skyline records the first free row in each column. Each full-height
 * column separates two connected components of the uncovered cells.
 */
export function componentColorBounds(skyline, side, remainingLabels) {
  let exceptionalTiles = 0;
  for (const label of remainingLabels) {
    if (label % 3 === 1) exceptionalTiles++;
  }

  const components = [];
  let requiredExceptionalTiles = 0;
  let checkerboardBalanced = true;
  let firstColumn = 0;
  let area = 0;
  let checkerboardDifference = 0;
  const rising = [0, 0, 0];
  const falling = [0, 0, 0];

  function finishComponent(endColumn) {
    if (area === 0) return;
    const risingMinimum = 3 * Math.max(...rising) - area;
    const fallingMinimum = 3 * Math.max(...falling) - area;
    const minimumExceptionalTiles = Math.max(risingMinimum, fallingMinimum);
    requiredExceptionalTiles += minimumExceptionalTiles;
    if (checkerboardDifference !== 0) checkerboardBalanced = false;
    components.push({
      firstColumn,
      endColumn,
      area,
      checkerboardDifference,
      rising: rising.slice(),
      falling: falling.slice(),
      minimumExceptionalTiles,
    });
    area = 0;
    checkerboardDifference = 0;
    rising.fill(0);
    falling.fill(0);
  }

  for (let column = 0; column <= side; column++) {
    const height = column === side ? side : skyline[column];
    const free = side - height;
    if (free === 0) {
      finishComponent(column);
      continue;
    }
    if (area === 0) firstColumn = column;
    area += free;
    if (free % 2 === 1) {
      checkerboardDifference += (column + height) % 2 === 0 ? 1 : -1;
    }

    const completePeriods = Math.floor(free / 3);
    for (let color = 0; color < 3; color++) {
      rising[color] += completePeriods;
      falling[color] += completePeriods;
    }
    for (let offset = 0; offset < free % 3; offset++) {
      const row = height + offset;
      rising[(column + row) % 3]++;
      falling[((column - row) % 3 + 3) % 3]++;
    }
  }

  return {
    checkerboardBalanced,
    modThreePossible: requiredExceptionalTiles <= exceptionalTiles,
    exceptionalTiles,
    requiredExceptionalTiles,
    components,
  };
}
