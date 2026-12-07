export const skylineFactory = () => {
  function componentColorBounds(skyline, side, remainingLabels) {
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


  function boundaryMargins(labels) {
    const ordered = [...labels].sort((a, b) => a - b);
    const margins = new Map(ordered.map(label => [label, 0]));
    let totalMaximumSide = 0;
    for (let position = 0; position + 1 < ordered.length; position++) {
      totalMaximumSide += ordered[position] + 1;
      const threshold = ordered[position + 1];
      if (totalMaximumSide >= threshold) continue;
      for (let small = 0; small <= position; small++) {
        margins.set(ordered[small], threshold);
      }
    }
    return margins;
  }

  function start(labels, side, hints = [], symmetry = false) {
    const ordered = [...labels].sort((a, b) => a - b);
    if (!ordered.length || ordered.length > 32 || new Set(ordered).size !== ordered.length ||
        ordered.some(label => !Number.isInteger(label) || label <= 0) ||
        ordered.reduce((sum, label) => sum + label * (label + 1), 0) !== side * side) {
      throw Error("Invalid square inventory");
    }
    return { side, labels: ordered, hints, symmetry, nodes: 0,
      metrics: { subsetLength: 0, capacity: 0, jointCapacity: 0, domain: 0,
        boundaryChoice: 0, boundaryPrefix: 0, boundarySection: 0, clippedSection: 0, componentArea: 0, checkerboard: 0, diagonalColor: 0, componentInventory: 0, emptyChoices: 0 },
      frames: [{ skyline: Array(side).fill(0),
        remaining: ordered.length === 32 ? 0xffffffff : 2 ** ordered.length - 1,
        entered: false, placed: null }],
      status: "running" };
  }

  function resume(state, budget) {
    if (state.status !== "running") return state;
    state.metrics.jointCapacity ??= 0;
    state.metrics.domain ??= 0;
    state.metrics.boundaryChoice ??= 0;
    state.metrics.boundaryPrefix ??= 0;
    state.metrics.boundarySection ??= 0;
    state.metrics.clippedSection ??= 0;
    state.metrics.componentArea ??= 0;
    state.metrics.checkerboard ??= 0;
    state.metrics.diagonalColor ??= 0;
    state.metrics.componentInventory ??= 0;
    const side = state.side;
    const allLabels = state.labels;
    const margins = boundaryMargins(allLabels);
    const hints = new Map(state.hints.map(tile => [tile[0], tile]));
    const reachableCache = new Map();
    const clippedCache = new Map();
    const marginIndices = allLabels.map((label, index) => ({ index, label, margin: margins.get(label) }))
      .filter(entry => entry.margin > 0);
    const eligibleAtDistance = Array.from({ length: Math.floor(side / 2) + 1 }, (_, distance) => {
      let eligible = 0;
      for (let index = 0; index < allLabels.length; index++) {
        if (margins.get(allLabels[index]) <= distance) eligible |= 2 ** index;
      }
      return eligible >>> 0;
    });
    const cutoff = (1n << BigInt(side + 1)) - 1n;
    const stop = state.nodes + budget;

    function obeysBoundary(tile) {
      const [label, left, bottom, width, height] = tile;
      const margin = margins.get(label);
      return left >= margin && bottom >= margin &&
        left + width <= side - margin && bottom + height <= side - margin;
    }

    // A legacy parent has already advanced its cursor past the invalid child.
    for (let depth = 1; depth < state.frames.length; depth++) {
      if (obeysBoundary(state.frames[depth].placed)) continue;
      state.frames.length = depth;
      state.metrics.boundaryPrefix++;
      break;
    }

    function members(mask) {
      const result = [];
      for (let index = 0; index < allLabels.length; index++) {
        if ((mask >>> index) & 1) result.push(index);
      }
      return result;
    }

    function hasLargestPlacement(skyline, indices) {
      const index = indices[indices.length - 1];
      const label = allLabels[index];
      const margin = margins.get(label);
      const constrained = state.symmetry && index === allLabels.length - 1;
      for (const rotated of constrained ? [0] : [0, 1]) {
        const width = label + rotated;
        const height = label + 1 - rotated;
        const maximumStart = constrained ?
          Math.min(side - width - margin, Math.floor((side - width) / 2)) :
          side - width - margin;
        const maximumBottom = constrained ?
          Math.min(side - height - margin, Math.floor((side - height) / 2)) :
          side - height - margin;
        if (maximumStart < margin || maximumBottom < margin) continue;
        const deque = [];
        let front = 0;
        for (let column = margin; column < maximumStart + width; column++) {
          while (deque.length > front && skyline[deque[deque.length - 1]] <= skyline[column]) {
            deque.pop();
          }
          deque.push(column);
          if (deque[front] <= column - width) front++;
          if (column + 1 >= margin + width && skyline[deque[front]] <= maximumBottom) return true;
        }
      }
      return false;
    }

    function reachableLengths(mask) {
      const cached = reachableCache.get(mask);
      if (cached !== undefined) return cached;
      let reachable = 1n;
      for (const index of members(mask)) {
        const label = BigInt(allLabels[index]);
        reachable = (reachable | (reachable << label) | (reachable << (label + 1n))) & cutoff;
      }
      if (reachableCache.size > 8192) reachableCache.clear();
      reachableCache.set(mask, reachable);
      return reachable;
    }

    function clippedLengths(eligible, start, end) {
      let both = eligible;
      let shortOnly = 0;
      for (const { index, label, margin } of marginIndices) {
        const bit = 2 ** index;
        if (!(eligible & bit)) continue;
        const room = Math.min(end, side - margin) - Math.max(start, margin);
        if (room >= label + 1 || room === end - start) continue;
        both = (both & ~bit) >>> 0;
        if (room >= label) shortOnly = (shortOnly | bit) >>> 0;
      }
      if (!shortOnly) return reachableLengths(both);
      const key = both + "/" + shortOnly;
      const cached = clippedCache.get(key);
      if (cached !== undefined) return cached;
      let reachable = reachableLengths(both);
      for (const index of members(shortOnly)) {
        reachable = (reachable | (reachable << BigInt(allLabels[index]))) & cutoff;
      }
      if (clippedCache.size > 2048) clippedCache.clear();
      clippedCache.set(key, reachable);
      return reachable;
    }

    function componentAreasFit(skyline, indices) {
      const areas = [];
      let currentArea = 0;
      for (const height of skyline) {
        if (height < side) currentArea += side - height;
        else if (currentArea) {
          areas.push(currentArea);
          currentArea = 0;
        }
      }
      if (currentArea) areas.push(currentArea);
      if (areas.length <= 1) return true;
      areas.sort((a, b) => a - b);
      // The complement of an attainable component is attainable as well.
      const tested = areas.length === 2 ? areas.slice(0, 1) : areas;
      const maximum = tested[tested.length - 1];
      const areaCutoff = (1n << BigInt(maximum + 1)) - 1n;
      let reachable = 1n;
      for (const index of indices) {
        const label = allLabels[index];
        const area = label * (label + 1);
        if (area <= maximum) reachable = (reachable | (reachable << BigInt(area))) & areaCutoff;
      }
      return tested.every(area => ((reachable >> BigInt(area)) & 1n) !== 0n);
    }

    // In a separated component, the same subset must supply both area and color.
    function componentInventoriesFit(color, indices) {
      if (color.components.length < 2) return true;
      const components = [...color.components].sort((left, right) => left.area - right.area);
      const tests = components.length === 2 ? components.slice(0, 1) : components;
      const maximum = tests[tests.length - 1].area;
      const cutoff = (1n << BigInt(maximum + 1)) - 1n;
      const byCount = Array(color.exceptionalTiles + 1).fill(0n);
      byCount[0] = 1n;
      let exceptionalSeen = 0;
      for (const index of indices) {
        const label = allLabels[index];
        const area = label * (label + 1);
        if (area > maximum) continue;
        const cost = Number(label % 3 === 1);
        exceptionalSeen += cost;
        for (let count = exceptionalSeen; count >= cost; count--) {
          byCount[count] |= (byCount[count - cost] << BigInt(area)) & cutoff;
        }
      }
      for (const component of tests) {
        const lower = component.minimumExceptionalTiles;
        const upper = color.exceptionalTiles - (color.requiredExceptionalTiles - lower);
        const bit = 1n << BigInt(component.area);
        let feasible = false;
        for (let count = lower; count <= upper; count++) {
          if ((byCount[count] & bit) !== 0n) {
            feasible = true;
            break;
          }
        }
        if (!feasible) return false;
      }
      return true;
    }

    function admissible(skyline, mask, indices) {
      if (!hasLargestPlacement(skyline, indices)) return "domain";
      const reachable = reachableLengths(mask);
      const possible = (bits, length) => ((bits >> BigInt(length)) & 1n) !== 0n;
      const eligibleMask = distance => (mask & eligibleAtDistance[distance]) >>> 0;
      const closestColumn = new Map();
      for (let column = 0; column < side; column++) {
        const height = skyline[column];
        const distance = Math.min(column, side - 1 - column);
        if (!closestColumn.has(height) || distance < closestColumn.get(height)) {
          closestColumn.set(height, distance);
        }
      }
      const levels = [...new Set([...closestColumn.keys(), side])].sort((a, b) => a - b);
      for (const [height, distance] of closestColumn) {
        const length = side - height;
        if (!possible(reachable, length)) return "subsetLength";
        const eligible = eligibleMask(distance);
        if (!possible(reachableLengths(eligible), length)) return "boundarySection";
        if (!possible(clippedLengths(eligible, height, side), length)) return "clippedSection";
      }
      const color = componentColorBounds(skyline, side, indices.map(index => allLabels[index]));
      if (!color.checkerboardBalanced) return "checkerboard";
      if (!color.modThreePossible) return "diagonalColor";
      if (closestColumn.has(side) && !componentAreasFit(skyline, indices)) return "componentArea";
      if (!componentInventoriesFit(color, indices)) return "componentInventory";
      const horizontal = new Uint32Array(side + 1);
      const vertical = new Uint32Array(side + 1);
      const joint = new Uint32Array(side + 1);
      for (const height of skyline) vertical[side - height] += side - height;
      for (let levelIndex = 0; levelIndex + 1 < levels.length; levelIndex++) {
        const bottom = levels[levelIndex];
        const top = levels[levelIndex + 1];
        const thickness = top - bottom;
        const bandEligible = eligibleMask(Math.min(bottom, side - top));
        const bandReachable = reachableLengths(bandEligible);
        let run = 0;
        for (let column = 0; column <= side; column++) {
          if (column < side && skyline[column] <= bottom) {
            run++;
          } else if (run) {
            if (!possible(reachable, run)) return "subsetLength";
            if (!possible(bandReachable, run)) return "boundarySection";
            if (!possible(clippedLengths(bandEligible, column - run, column), run)) return "clippedSection";
            horizontal[run] += run * thickness;
            for (let runColumn = column - run; runColumn < column; runColumn++) {
              const clearance = Math.min(run, side - skyline[runColumn]);
              joint[clearance] += thickness;
            }
            run = 0;
          }
        }
      }
      for (let length = side - 1; length >= 0; length--) {
        horizontal[length] += horizontal[length + 1];
        vertical[length] += vertical[length + 1];
        joint[length] += joint[length + 1];
      }
      let required = 0;
      for (let position = indices.length - 1; position >= 0; position--) {
        const label = allLabels[indices[position]];
        required += label * (label + 1);
        if (required > horizontal[label] || required > vertical[label]) return "capacity";
        if (required > joint[label]) return "jointCapacity";
      }
      return null;
    }

    function choices(frame, indices) {
      let bottom = side;
      for (const value of frame.skyline) bottom = Math.min(bottom, value);
      const left = frame.skyline.indexOf(bottom);
      let gap = 0;
      while (left + gap < side && frame.skyline[left + gap] === bottom) gap++;
      const result = [];
      for (let position = indices.length - 1; position >= 0; position--) {
        const index = indices[position], label = allLabels[index];
        for (const rotated of [0, 1]) {
          const width = label + rotated, height = label + 1 - rotated;
          if (width > gap || bottom + height > side) continue;
          if (state.symmetry && index === allLabels.length - 1 &&
              (rotated || 2 * left + width > side || 2 * bottom + height > side)) continue;
          const tile = [label, left, bottom, width, height];
          if (!obeysBoundary(tile)) {
            state.metrics.boundaryChoice++;
            continue;
          }
          const hint = hints.get(label);
          const cost = hint ? Math.abs(left - hint[1]) + Math.abs(bottom - hint[2]) +
            Math.abs(width - hint[3]) : side;
          result.push({ index, tile, cost });
        }
      }
      result.sort((a, b) => a.cost - b.cost || b.index - a.index || a.tile[3] - b.tile[3]);
      return result;
    }

    while (state.frames.length && state.nodes < stop) {
      const frame = state.frames[state.frames.length - 1];
      if (!frame.entered) {
        state.nodes++;
        frame.entered = true;
        if (frame.remaining === 0) {
          if (frame.skyline.some(height => height !== side)) throw Error("Area conservation failed");
          state.status = "packing";
          state.tiles = state.frames.slice(1).map(entry => entry.placed);
          return state;
        }
        const indices = members(frame.remaining);
        const obstruction = admissible(frame.skyline, frame.remaining, indices);
        if (obstruction) {
          state.metrics[obstruction]++;
          state.frames.pop();
          continue;
        }
        frame.choices = choices(frame, indices);
        frame.cursor = 0;
        if (!frame.choices.length) {
          state.metrics.emptyChoices++;
          state.frames.pop();
          continue;
        }
      }
      if (frame.cursor >= frame.choices.length) {
        state.frames.pop();
        continue;
      }
      const choice = frame.choices[frame.cursor++];
      if (!obeysBoundary(choice.tile)) {
        state.metrics.boundaryChoice++;
        continue;
      }
      const [, left, bottom, width, height] = choice.tile;
      const skyline = frame.skyline.slice();
      for (let column = left; column < left + width; column++) {
        if (skyline[column] !== bottom) throw Error("Skyline overlap");
        skyline[column] = bottom + height;
      }
      state.frames.push({ skyline, remaining: (frame.remaining ^ (2 ** choice.index)) >>> 0,
        placed: choice.tile, entered: false });
    }
    if (!state.frames.length) state.status = "exhausted";
    return state;
  }

  function normalize(tiles, side) {
    let result = tiles.map(tile => [...tile]);
    let largest = result.reduce((left, right) => left[0] > right[0] ? left : right);
    if (largest[3] === largest[0] + 1) {
      result = result.map(([label, x, y, width, height]) => [label, y, x, height, width]);
    }
    largest = result.reduce((left, right) => left[0] > right[0] ? left : right);
    if (2 * largest[1] + largest[3] > side) {
      result = result.map(([label, x, y, width, height]) => [label, side - x - width, y, width, height]);
    }
    largest = result.reduce((left, right) => left[0] > right[0] ? left : right);
    if (2 * largest[2] + largest[4] > side) {
      result = result.map(([label, x, y, width, height]) => [label, x, side - y - height, width, height]);
    }
    return result;
  }
  return { start, resume, normalize, boundaryMargins };
};
