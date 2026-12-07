import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

/** Decode one flattened Bouwkamp row using the lowest unfilled horizontal interval. */
export function rectangleFromCode(numbers, expectedAspect = 2) {
  const [order, width, height, ...scales] = numbers;
  if (order !== scales.length || !Number.isSafeInteger(width) || !Number.isSafeInteger(height) ||
      width <= 0 || height <= 0 || (expectedAspect !== null && width !== expectedAspect * height)) {
    throw new Error("Invalid rectangle header");
  }
  if (new Set(scales).size !== order || scales.some(k => !Number.isSafeInteger(k) || k <= 0)) {
    throw new Error("Scales must be distinct positive integers");
  }
  const skyline = new Uint32Array(width);
  const squares = [];
  for (const side of scales) {
    let y = height;
    let x = 0;
    for (let column = 0; column < width; column++) {
      if (skyline[column] < y) {
        y = skyline[column];
        x = column;
      }
    }
    if (x + side > width || y + side > height) throw new Error("Square outside rectangle");
    for (let column = x; column < x + side; column++) {
      if (skyline[column] !== y) throw new Error("Square overlaps existing placement");
    }
    skyline.fill(y + side, x, x + side);
    squares.push([side, x, y]);
  }
  if (skyline.some(y => y !== height)) throw new Error("Rectangle has an uncovered cell");
  return { width, height, squares };
}

/** Stretch vertically, dilate, then split each domino at its middle minus one. */
export function oblongsFromRectangle(rectangle, multiplier = 2) {
  if (!Number.isSafeInteger(multiplier) || multiplier < 1) throw new Error("Invalid multiplier");
  const tiles = [];
  for (const [scale, x, y] of rectangle.squares) {
    const center = multiplier * scale;
    if (center < 2) throw new Error("Degenerate first oblong");
    const left = multiplier * x;
    const bottom = 2 * multiplier * y;
    tiles.push([center - 1, left, bottom, center, center - 1]);
    tiles.push([center, left, bottom + center - 1, center, center + 1]);
  }
  const side = multiplier * rectangle.width;
  const inventory = new Set();
  let area = 0;
  for (let index = 0; index < tiles.length; index++) {
    const [label, x, y, width, height] = tiles[index];
    if (inventory.has(label)) throw new Error("Repeated oblong label");
    inventory.add(label);
    if (Math.min(width, height) !== label || Math.max(width, height) !== label + 1) {
      throw new Error("Incorrect oblong dimensions");
    }
    if (x < 0 || y < 0 || x + width > side || y + height > side) {
      throw new Error("Oblong outside the square");
    }
    area += width * height;
    for (let previous = 0; previous < index; previous++) {
      const [, a, b, c, d] = tiles[previous];
      if (x < a + c && a < x + width && y < b + d && b < y + height) {
        throw new Error("Overlapping oblong interiors");
      }
    }
  }
  if (area !== side * side) throw new Error("Incorrect total area");
  return { side, tiles };
}

export function verifyCatalogue(contents) {
  const rows = contents.trim().split(/\r?\n/).map(line => line.trim().split(/\s+/).map(Number));
  const boards = rows.map(row => oblongsFromRectangle(rectangleFromCode(row), 2));
  return {
    rows: rows.length,
    oblongs: boards.reduce((total, board) => total + board.tiles.length, 0),
    coveredArea: boards.reduce((total, board) => total + board.side * board.side, 0),
    minimumSide: Math.min(...boards.map(board => board.side)),
    maximumSide: Math.max(...boards.map(board => board.side)),
    boards
  };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const contents = readFileSync(new URL("aspect-two-perfect-rectangles.table", import.meta.url), "utf8");
  const result = verifyCatalogue(contents);
  const { boards, ...summary } = result;
  console.log(JSON.stringify(summary));
}
