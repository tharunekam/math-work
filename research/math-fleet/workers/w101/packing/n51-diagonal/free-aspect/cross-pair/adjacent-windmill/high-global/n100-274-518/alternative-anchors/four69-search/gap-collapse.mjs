import { horizontalSegments } from "./contact.mjs";
import { cavityTools } from "./cavity-transfers.mjs";

export const makeGapRepair = (horizontalSegments, cavity) => {
  const modulus = 1009;
  for (let divisor = 2; divisor * divisor <= modulus; divisor++) {
    if (modulus % divisor === 0) throw new Error("composite arithmetic modulus");
  }

  function partition(side, tiles) {
    if (!Number.isInteger(side) || side <= 0) throw new Error("invalid side");
    if (new Set(tiles.map(tile => tile[0])).size !== tiles.length) throw new Error("repeated label");
    for (const tile of tiles) {
      const [label, x, y, width, height] = tile;
      if (!tile.every(Number.isInteger) || label <= 0 || x < 0 || y < 0 ||
          x + width > side || y + height > side ||
          Math.min(width, height) !== label || Math.max(width, height) !== label + 1) {
        throw new Error("invalid input tile");
      }
    }
    let free = cavity.freeRectangles(side, tiles);
    const gaps = [];
    while (free.length) {
      let chosen = free[0];
      for (const rectangle of free) {
        if (rectangle[2] * rectangle[3] > chosen[2] * chosen[3]) chosen = rectangle;
      }
      gaps.push(chosen);
      free = cavity.subtract(free, [0, ...chosen]);
    }
    const rectangles = [...tiles.map(tile => tile.slice(1)), ...gaps];
    const cells = new Uint8Array(side * side);
    for (const [x, y, width, height] of rectangles) {
      for (let row = y; row < y + height; row++) {
        for (let column = x; column < x + width; column++) {
          const cell = row * side + column;
          if (cells[cell]) throw new Error("partition overlap");
          cells[cell] = 1;
        }
      }
    }
    if (cells.some(value => value !== 1)) throw new Error("partition gap");
    return { side, tiles, gaps, rectangles };
  }

  function model(input) {
    const { side, rectangles } = input;
    if (side >= modulus) throw new Error("coordinate range exceeds modulus");
    const yAxis = horizontalSegments(rectangles, side);
    const xAxis = horizontalSegments(rectangles.map(([x, y, w, h]) => [y, x, h, w]), side);
    const sourceCoordinates = [];
    function axisVariables(axis) {
      return axis.nodes.map((node, index) => {
        if (index === axis.bottom || index === axis.top) return -1;
        sourceCoordinates.push(node[0]);
        return sourceCoordinates.length - 1;
      });
    }
    const xVariables = axisVariables(xAxis);
    const yVariables = axisVariables(yAxis);
    const count = sourceCoordinates.length;
    function dimension(axis, variables, index) {
      const coefficients = new Int32Array(count);
      let constant = 0;
      for (const [node, sign] of [[axis.ends[index][0], -1], [axis.ends[index][1], 1]]) {
        if (variables[node] >= 0) coefficients[variables[node]] += sign;
        else if (node === axis.top) constant += sign * side;
      }
      return { coefficients, constant };
    }
    const widths = rectangles.map((_, index) => dimension(xAxis, xVariables, index));
    const heights = rectangles.map((_, index) => dimension(yAxis, yVariables, index));
    function position(axis, variables, node, values) {
      return variables[node] >= 0 ? values[variables[node]] : node === axis.top ? side : 0;
    }
    function coordinates(index, values) {
      const x = position(xAxis, xVariables, xAxis.ends[index][0], values);
      const right = position(xAxis, xVariables, xAxis.ends[index][1], values);
      const y = position(yAxis, yVariables, yAxis.ends[index][0], values);
      const top = position(yAxis, yVariables, yAxis.ends[index][1], values);
      return [x, y, right - x, top - y];
    }
    return { ...input, count, widths, heights, sourceCoordinates, coordinates };
  }

  function constraint(dimensions, value, count) {
    const row = new Int32Array(count + 1);
    row[count] = value;
    for (const dimension of dimensions) {
      row[count] -= dimension.constant;
      for (let column = 0; column < count; column++) row[column] += dimension.coefficients[column];
    }
    return row;
  }

  function residue(value) {
    const reduced = value % modulus;
    return reduced < 0 ? reduced + modulus : reduced;
  }

  function inverse(value) {
    let result = 1;
    let power = value;
    let exponent = modulus - 2;
    while (exponent) {
      if (exponent % 2) result = (result * power) % modulus;
      power = (power * power) % modulus;
      exponent = Math.floor(exponent / 2);
    }
    if ((result * value) % modulus !== 1) throw new Error("invalid field inverse");
    return result;
  }

  function eliminate(rows, count) {
    const matrix = rows.map(row => Int32Array.from(row, residue));
    const pivots = [];
    let rank = 0;
    for (let column = 0; column < count && rank < matrix.length; column++) {
      let pivot = rank;
      while (pivot < matrix.length && matrix[pivot][column] === 0) pivot++;
      if (pivot === matrix.length) continue;
      [matrix[rank], matrix[pivot]] = [matrix[pivot], matrix[rank]];
      const scale = inverse(matrix[rank][column]);
      for (let j = column; j <= count; j++) matrix[rank][j] = (matrix[rank][j] * scale) % modulus;
      for (let row = 0; row < matrix.length; row++) {
        if (row === rank || matrix[row][column] === 0) continue;
        const factor = matrix[row][column];
        for (let j = column; j <= count; j++) {
          matrix[row][j] = residue(matrix[row][j] - factor * matrix[rank][j]);
        }
      }
      pivots.push(column);
      rank++;
    }
    for (let row = rank; row < matrix.length; row++) {
      if (matrix[row][count] !== 0) return { inconsistent: true, rank };
    }
    return { inconsistent: false, rank, matrix: matrix.slice(0, rank), pivots };
  }

  function recover(system, freeValues, count) {
    const values = freeValues.slice();
    for (let row = system.rank - 1; row >= 0; row--) {
      const column = system.pivots[row];
      let value = system.matrix[row][count];
      for (let j = column + 1; j < count; j++) value -= system.matrix[row][j] * values[j];
      values[column] = residue(value);
    }
    return values;
  }

  function reducedDimension(dimension, system, count) {
    const coefficients = Int32Array.from(dimension.coefficients, residue);
    for (let row = 0; row < system.rank; row++) {
      const pivot = system.pivots[row];
      const factor = coefficients[pivot];
      if (!factor) continue;
      for (let column = pivot; column < count; column++) {
        coefficients[column] = residue(coefficients[column] - factor * system.matrix[row][column]);
      }
    }
    return coefficients;
  }

  function attempt(data, missing, target, collapses, options = {}) {
    const realCount = data.tiles.length;
    const positive = [...data.tiles.map((tile, index) => [index, tile[0]]),
      [realCount + target, missing]];
    const rows = data.tiles.map((tile, index) =>
      constraint([data.widths[index], data.heights[index]], 2 * tile[0] + 1, data.count));
    for (let gap = 0; gap < data.gaps.length; gap++) {
      const index = realCount + gap;
      if (gap === target) {
        rows.push(constraint([data.widths[index], data.heights[index]], 2 * missing + 1, data.count));
      } else {
        rows.push(constraint([collapses[gap] === 0 ? data.widths[index] : data.heights[index]], 0, data.count));
      }
    }
    const statistics = { nodes: 0, inconsistent: 0, unique: 0, singular: 0,
      orientationBranches: 0, invalidRange: 0, invalidShape: 0, invalidGeometry: 0,
      unresolved: 0, capped: false };
    let answer = null;
    const nodeLimit = options.nodeLimit ?? 2000;
    function validateValues(values) {
      if (values.some(value => value < 0 || value > data.side)) {
        statistics.invalidRange++;
        return null;
      }
      for (const row of rows) {
        let lhs = 0;
        for (let column = 0; column < data.count; column++) lhs += row[column] * values[column];
        if (lhs !== row[data.count]) {
          statistics.invalidGeometry++;
          return null;
        }
      }
      const tiles = [];
      for (const [index, label] of positive) {
        const [x, y, width, height] = data.coordinates(index, values);
        if (Math.min(width, height) !== label || Math.max(width, height) !== label + 1) {
          statistics.invalidShape++;
          return null;
        }
        if (x < 0 || y < 0 || x + width > data.side || y + height > data.side) {
          statistics.invalidGeometry++;
          return null;
        }
        tiles.push([label, x, y, width, height]);
      }
      for (let i = 0; i < tiles.length; i++) {
        const [, x, y, w, h] = tiles[i];
        for (let j = 0; j < i; j++) {
          const [, u, v, a, b] = tiles[j];
          if (x < u + a && u < x + w && y < v + b && v < y + h) {
            statistics.invalidGeometry++;
            return null;
          }
        }
      }
      if (tiles.reduce((sum, tile) => sum + tile[3] * tile[4], 0) !== data.side * data.side) {
        statistics.invalidGeometry++;
        return null;
      }
      return tiles;
    }
    function visit(extra, depth) {
      if (answer || statistics.capped) return;
      if (++statistics.nodes > nodeLimit) { statistics.capped = true; return; }
      const system = eliminate([...rows, ...extra], data.count);
      if (system.inconsistent) { statistics.inconsistent++; return; }
      if (system.rank === data.count) {
        statistics.unique++;
        answer = validateValues(recover(system, Array(data.count).fill(0), data.count));
        return;
      }
      statistics.singular++;
      let branching = null;
      for (const [index, label] of positive) {
        if (reducedDimension(data.widths[index], system, data.count).some(value => value !== 0)) {
          branching = [index, label];
          break;
        }
      }
      if (!branching || depth >= (options.depthLimit ?? 12)) {
        statistics.unresolved++;
        answer = validateValues(recover(system, data.sourceCoordinates, data.count));
        return;
      }
      statistics.orientationBranches++;
      const [index, label] = branching;
      visit([...extra, constraint([data.widths[index]], label, data.count)], depth + 1);
      visit([...extra, constraint([data.widths[index]], label + 1, data.count)], depth + 1);
    }
    visit([], 0);
    return { target, collapses, statistics, answer };
  }

  return { partition, model, attempt, eliminate, constraint, modulus };
};

export const gapRepair = makeGapRepair(horizontalSegments, cavityTools);
