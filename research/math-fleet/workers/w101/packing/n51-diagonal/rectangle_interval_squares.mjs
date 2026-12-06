import { fileURLToPath } from "node:url";

export function recoverCoordinates(width, height, schedule) {
  const columns = new Uint32Array(width);
  const placements = [];
  const wide = schedule.length > 52;
  const bits = schedule.map((_,i) => wide ? (1n << BigInt(i)) : 2 ** i);
  const member = wide ? (m,b) => !!(m & b) : (m,b) => Math.floor(m/b) % 2 !== 0;
  const failed = new Set();
  let nodes = 0;

  function search(remaining) {
    nodes++;
    if (!remaining) return true;
    let y = height;
    let x = 0;
    for (let column = 0; column < width; column++) {
      if (columns[column] < y) {
        y = columns[column];
        x = column;
      }
    }
    let right = x + 1;
    while (right < width && columns[right] === y) right++;
    const key = remaining + ":" + Array.from(columns).join(",");
    if (failed.has(key)) return false;

    for (let index = 0; index < schedule.length; index++) {
      const bit = bits[index];
      if (!member(remaining,bit)) continue;
      const [label, start, tileWidth, tileHeight] = schedule[index];
      if (start !== y || x + tileWidth > right) continue;
      for (let column = x; column < x + tileWidth; column++) columns[column] += tileHeight;
      placements.push([label, x, y, tileWidth, tileHeight]);
      if (search(remaining - bit)) return true;
      placements.pop();
      for (let column = x; column < x + tileWidth; column++) columns[column] -= tileHeight;
    }
    failed.add(key);
    return false;
  }

  const initial = wide ? (1n << BigInt(schedule.length))-1n : 2 ** schedule.length - 1;
  const found = search(initial);
  return [found ? placements : null, nodes];
}

let lastWidthTables = null;

// A two-board search uses a horizontal barrier halfway up the enclosing rectangle.
// Reflections within the squares make the largest rectangle vertical. Board interchange
// puts this domino in the first square. Its coordinates remain unrestricted.
export function eventsFrom(width, height, mask, cap, wideFirst = false, tileKind = "domino",
    firstRowStart = 0, firstRowCount = Infinity, singleRectangle = false, gateFactory = null, acceptSubset = null, optionalGateFactory = null) {
  if (acceptSubset !== null && (typeof acceptSubset !== "function" || !singleRectangle)) {
    throw Error("Subset search requires a single rectangle and an acceptance callback");
  }
  if (!Number.isSafeInteger(firstRowStart) || firstRowStart < 0 ||
      (firstRowCount !== Infinity && (!Number.isSafeInteger(firstRowCount) || firstRowCount < 0)) ||
      (firstRowCount !== Infinity && !Number.isSafeInteger(firstRowStart + firstRowCount))) {
    throw new Error("Expected a nonnegative, safely indexed first-row range");
  }
  const firstRowLimit = firstRowStart + firstRowCount;
  if (singleRectangle) {
    if (!Number.isSafeInteger(width)||!Number.isSafeInteger(height)||width<1||height<1)
      throw new Error("Expected positive integral rectangle dimensions");
  } else if (!Number.isSafeInteger(width)||width<2||width%2||(height!==width&&height!==2*width)) {
    throw new Error("Expected one or two equal even-sided squares");
  }
  if (optionalGateFactory && (!acceptSubset || tileKind!=="oblong" || width!==height))
    throw Error("Optional diagonal gates need a single square of raw oblongs");
  const fixedLargest = !singleRectangle || width===height;
  if (tileKind !== "domino" && tileKind !== "oblong") throw new Error("Unknown rectangle family");
  const longSide = label => tileKind === "domino" ? 2 * label : label + 1;
  mask = String(mask).replace(/^0x/i, "").toLowerCase();
  const labels = [];
  let inventory = BigInt("0x" + mask);
  for (let label = 1; inventory; label++, inventory >>= 1n) {
    if (inventory & 1n) labels.push(label);
  }
  if (labels.length > (acceptSubset ? 96 : 40)) throw new Error("Unsupported inventory size for the subset tables");
  const area = labels.reduce((total, label) => total + label * longSide(label), 0);
  if (!Number.isSafeInteger(area) || (acceptSubset ? area < width * height : area !== width * height)) throw new Error("Area mismatch");
  const allRequired = area === width*height;
  if (acceptSubset && gateFactory && !allRequired) throw new Error("A fixed-inventory gate requires every available tile");
  if (labels.some(k=>k>Math.min(width,height)||longSide(k)>Math.max(width,height)||
      (!singleRectangle&&longSide(k)>width))) throw new Error("Tile exceeds the board dimensions");
  labels.reverse();
  const count = labels.length;
  const firstFitting = acceptSubset ? Array.from({length:height+1}, (_,span) => {
    const i = labels.findIndex(k=>k<=span);
    return i < 0 ? labels.length : i;
  }) : null;
  const optionalGate = optionalGateFactory ? optionalGateFactory(width,height,labels) : null;
  const gate=gateFactory?gateFactory(width,height,labels):null;let gateRejected=0;
  const wide = count > 52;
  const bits = labels.map((_,i) => wide ? (1n << BigInt(i)) : 2 ** i);
  const member = wide ? (m,b) => !!(m & b) : (m,b) => Math.floor(m/b) % 2 !== 0;
  const suffix = wide ? (m,i) => m & ~((1n << BigInt(i))-1n) : (m,i) => m - m % 2**i;
  const all = wide ? (1n << BigInt(count))-1n : 2 ** count - 1;
  let placedArea = 0, areaPrunes = 0;
  // On shallow top slivers few distinct labels fit. Exact subset-area sums
  // over the smallest labels complement the width projections there.
  const areaEntries = Math.min(18,count);
  const areaIndex = count - areaEntries;
  const areaDivisor = 2**areaIndex;
  const halfArea = (width*height)/2;
  const areaCap = acceptSubset ? (1n << BigInt(Math.floor(halfArea)+1))-1n : 0n;
  const sums = new Map([[0,1n]]);
  function smallAreaSums(m) {
    const cached = sums.get(m);
    if(cached!==undefined)return cached;
    const bit=m&-m, i=31-Math.clz32(bit);
    const sub=smallAreaSums(m-bit), k=labels[areaIndex+i];
    const result=(sub | (sub << BigInt(k*longSide(k)/2))) & areaCap;
    if(sums.size>12000){sums.clear();sums.set(0,1n);}
    sums.set(m,result);return result;
  }
  const half = count >> 1;
  const lowerRadix = 2 ** half;
  const lowerMask = lowerRadix - 1;
  const halfBits = BigInt(half);
  const lowerBits = (1n << halfBits)-1n;
  const widthMask = (1n << BigInt(width + 1)) - 1n;
  const shifts = Array.from({ length: width + 1 }, (_, gap) => BigInt(width - gap));
  const ends = new Int32Array(height + 1);
  const schedule = [];
  const failedProfiles = new Set();
  const twoBoards = !singleRectangle && height === 2 * width;
  let solution = null;
  let complete = 0;
  let geometryNodes = 0;
  let geometryTests = 0;
  let firstBoardTests = 0;
  let firstBoardFeasible = 0;
  let visits = 0;
  let firstRows = 0;
  let firstRowsTested = 0;
  let rootsExhausted = 0;
  let currentFirstRow = null;
  let rangeFinished = false;
  let budgetStopped = false;
  let stopped = false;
  let pruned = 0;
  let maximumPlaced = 0;
  let cacheHits = 0;

  function widthTable(scales, reverse) {
    const table = new Array(2 ** scales.length);
    table[0] = reverse ? 1n << BigInt(width) : 1n;
    for (let subset = 1; subset < table.length; subset++) {
      const bit = subset & -subset;
      const scale = scales[31 - Math.clz32(bit)];
      const label = BigInt(scale);
      const longer = BigInt(longSide(scale));
      const previous = table[subset ^ bit];
      table[subset] = reverse
        ? previous | (previous >> label) | (previous >> longer)
        : (previous | (previous << label) | (previous << longer)) & widthMask;
    }
    return table;
  }

  const tableKey = width + "/" + tileKind + "/" + mask;
  const lazyWidths = acceptSubset && count > 32;
  if (!lazyWidths && lastWidthTables?.key !== tableKey) {
    lastWidthTables = {
      key: tableKey,
      low: widthTable(labels.slice(0, half), false),
      high: widthTable(labels.slice(half), true)
    };
  }
  // A large optional inventory visits only part of the half-mask tables.
  // Cache the same bitset recurrence on demand, keeping memory bounded.
  function sparseTable(scales, reverse) {
    const zero = reverse ? (1n << BigInt(width)) : 1n;
    const memo = new Map([[0,zero]]);
    function get(subset) {
      const old = memo.get(subset);
      if (old !== undefined) return old;
      const lo = subset >>> 0, hi = Math.floor(subset / 4294967296);
      const index = lo ? 31-Math.clz32(lo & -lo) : 63-Math.clz32(hi & -hi);
      const k = scales[index];
      const previous = get(subset - 2**index);
      const short = BigInt(k), long = BigInt(longSide(k));
      const result = reverse ? previous | (previous >> short) | (previous >> long)
        : (previous | (previous << short) | (previous << long)) & widthMask;
      if (memo.size >= 120000) { memo.clear(); memo.set(0,zero); }
      memo.set(subset,result);
      return result;
    }
    return get;
  }
  const denseTables = lastWidthTables;
  const getLow = lazyWidths ? sparseTable(labels.slice(0,half), false) : i => denseTables.low[i];
  const getHigh = lazyWidths ? sparseTable(labels.slice(half), true) : i => denseTables.high[i];
  function canFillWidth(remaining, gap) {
    const low = wide ? Number(remaining & lowerBits) : remaining & lowerMask;
    const high = wide ? Number(remaining >> halfBits) : Math.floor(remaining / lowerRadix);
    return !!(getLow(low) & (getHigh(high) >> shifts[gap]));
  }

  let areaLow;
  let areaHigh;
  if (twoBoards) {
    const target = width * width / 2;
    const areaMask = (1n << BigInt(target + 1)) - 1n;
    function areaTable(scales, reverse) {
      const table = new Array(2 ** scales.length);
      table[0] = reverse ? 1n << BigInt(target) : 1n;
      for (let subset = 1; subset < table.length; subset++) {
        const bit = subset & -subset;
        const label = scales[31 - Math.clz32(bit)];
        const square = BigInt(label * longSide(label) / 2);
        const previous = table[subset ^ bit];
        table[subset] = reverse ? previous | (previous >> square)
          : (previous | (previous << square)) & areaMask;
      }
      return table;
    }
    areaLow = areaTable(labels.slice(0, half), false);
    areaHigh = areaTable(labels.slice(half), true);
  }

  function canLeaveSecondBoard(remaining) {
    const low = remaining & lowerMask;
    const high = Math.floor(remaining / lowerRadix);
    return !!(areaLow[low] & areaHigh[high]);
  }

  // Initial-row choices use labels in increasing index order. Before the first
  // event, every index at or beyond start remains available. This suffix table
  // counts entire first-row subtrees, so resumption can skip them exactly.
  let firstRowCounts = null;
  if (!twoBoards && firstRowStart > 0) {
    firstRowCounts = Array.from({ length: count + 1 }, () => Array(width + 1).fill(0n));
    firstRowCounts[count][0] = 1n;
    for (let index = count - 1; index >= 0; index--) {
      const label = labels[index];
      const longer = longSide(label);
      const current = firstRowCounts[index];
      const later = firstRowCounts[index + 1];
      for (let gap = 0; gap <= width; gap++) {
        current[gap] = later[gap];
        if (gap >= label && longer <= height) current[gap] += later[gap - label];
        if ((!fixedLargest || index > 0) && gap >= longer && label <= height) current[gap] += later[gap - longer];
      }
    }
  }

  function fill(y, gap, remaining, start) {
    if (twoBoards && y < width && !canLeaveSecondBoard(remaining)) return false;
    if (!gap) {
      if (y !== 0) return nextEvent(y, remaining);
      const ordinal = firstRows++;
      if (!Number.isSafeInteger(firstRows)) throw new Error("First-row ordinal exceeds exact indexing");
      if (ordinal < firstRowStart) return false;
      if (ordinal >= firstRowLimit) {
        rangeFinished = true;
        stopped = true;
        return false;
      }
      currentFirstRow = ordinal;
      firstRowsTested++;
      const found = nextEvent(y, remaining);
      if (!found && !stopped) rootsExhausted++;
      return found;
    }
    if (y === 0 && firstRowCounts && firstRows < firstRowStart) {
      const countHere = firstRowCounts[start][gap];
      if (countHere <= BigInt(firstRowStart - firstRows)) {
        firstRows += Number(countHere);
        return false;
      }
    }
    if (acceptSubset) start = Math.max(start, firstFitting[height-y]);
    const allowed = suffix(remaining,start);
    if (start >= count || !canFillWidth(allowed, gap)) return false;

    let totalWidth = 0;
    let smallest = 0;
    for (let index = start; index < count; index++) {
      const present = member(remaining,bits[index]);
      const label = labels[index];
      if (present && label <= gap && label <= height - y) {
        totalWidth += longSide(label);
        smallest = label;
      }
    }
    if (totalWidth < gap || !smallest || smallest > gap) return false;

    for (let index = start; index < count; index++) {
      const bit = bits[index];
      if (!member(remaining,bit)) continue;
      const label = labels[index];
      const longer = longSide(label);
      const orientations = wideFirst ? [longer, label] : [label, longer];
      for (const tileWidth of orientations) {
        if (tileWidth > gap || (fixedLargest && index === 0 && tileWidth === longer)) continue;
        const tileHeight = label + longer - tileWidth;
        if (y + tileHeight > height ||
            (twoBoards && y < width && y + tileHeight > width)) continue;
        ends[y + tileHeight] += tileWidth;
        schedule.push([label, y, tileWidth, tileHeight]);
        placedArea += tileWidth*tileHeight;
        if (fill(y, gap - tileWidth, remaining - bit, index + 1)) return true;
        placedArea -= tileWidth*tileHeight;
        schedule.pop();
        ends[y + tileHeight] -= tileWidth;
        if (stopped) return false;
      }
    }
    return false;
  }

  function nextEvent(y, remaining) {
    visits++;
    if (visits > cap) {
      budgetStopped = true;
      stopped = true;
      return false;
    }
    maximumPlaced = Math.max(maximumPlaced, schedule.length);
    if(gate&&!gate(remaining,y,schedule)){gateRejected++;return false;}
    let next = y + 1;
    while (next < height && !ends[next]) next++;
    if (next === height) {
      if ((!acceptSubset && remaining) || ends[height] !== width) return false;
      complete++;
      geometryTests++;
      const [placement, nodes] = recoverCoordinates(width, height, schedule);
      geometryNodes += nodes;
      if (placement && (!acceptSubset || acceptSubset(placement))) {
        solution = placement;
        return true;
      }
      return false;
    }
    if (twoBoards && next === width) {
      if (remaining % 2) return false;
      geometryTests++;
      firstBoardTests++;
      const firstSchedule = schedule.filter(tile => tile[1] < width);
      const [placement, nodes] = recoverCoordinates(width, width, firstSchedule);
      geometryNodes += nodes;
      if (!placement) return false;
      firstBoardFeasible++;
    }
    if (!remaining) return false;
    if (!acceptSubset) {
      const low = remaining >>> 0, high = Math.floor(remaining / 4294967296);
      const first = low ? 31-Math.clz32(low & -low) : 63-Math.clz32(high & -high);
      if (labels[first] > height-next) { pruned++; return false; }
    }
    const available = acceptSubset ? suffix(remaining,firstFitting[height-next]) : remaining;
    if(acceptSubset && allRequired && available !== remaining) { pruned++; return false; }
    if(acceptSubset && !allRequired && firstFitting[height-next] >= areaIndex) {
      const small = wide ? Number(available >> BigInt(areaIndex)) : Math.floor(available / areaDivisor);
      const missing = width*height-placedArea;
      if((missing%2) || !(smallAreaSums(small) & (1n << BigInt(missing/2)))) {
        areaPrunes++;
        return false;
      }
    }
    let released = 0;
    for (let level = next; level < height; level++) {
      released += ends[level];
      if (ends[level] && !canFillWidth(available, released)) {
        pruned++;
        return false;
      }
    }

    let key = available + ":" + next + ":";
    for (let level = next; level <= height; level++) {
      if (ends[level]) key += level + "," + ends[level] + "/";
    }
    if (failedProfiles.has(key)) {
      cacheHits++;
      return false;
    }
    if (optionalGate && !optionalGate(remaining,height-next,width*height-placedArea,schedule)) {
      gateRejected++;
      return false;
    }

    // Geometry depends on earlier start times. Cache a failed interval profile
    // only when no coordinate-realization test occurred anywhere below it.
    const previousTests = geometryTests;
    const previousGateRejections=gateRejected;
    const found = fill(next, ends[next], remaining, 0);
    if (!found && !stopped && previousTests === geometryTests && previousGateRejections === gateRejected && failedProfiles.size < 300000) {
      failedProfiles.add(key);
    }
    return found;
  }

  const found = fill(0, width, all, 0);
  const rootEnumerationComplete = !found && !stopped;
  const completeRootCoverage = rootEnumerationComplete && firstRowStart === 0;
  const status = found ? "witness" : budgetStopped ? "partial"
    : completeRootCoverage ? "excluded" : "range_excluded";
  return {
    method: twoBoards ? "two equal squares with a hard middle barrier" : "descending-scale interval search",
    tileKind, wideFirst, cacheHits, firstBoardTests, firstBoardFeasible, geometricTests: geometryTests,
    width, height, mask, status,
    firstRowStart, firstRowCount: firstRowCount === Infinity ? null : firstRowCount,
    firstRowsTested, rootsExhausted,
    lastExhaustedFirstRow: rootsExhausted ? firstRowStart + rootsExhausted - 1 : null,
    nextFirstRow: firstRowStart + rootsExhausted,
    partialFirstRow: budgetStopped ? currentFirstRow : null,
    rangeFinished, rootEnumerationComplete, completeRootCoverage,
    visits, roots: firstRows, pruned, maxTilesInSomeSchedule: maximumPlaced,
    complete, geoNodes: geometryNodes, solution,...(acceptSubset?{optionalInventory:true,areaPrunes}:{}),...((gate||optionalGate)?{gateRejected}: {}),...(optionalGate?.statistics?{optionalGate:optionalGate.statistics}:{})
  };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [side, boardCount, mask, budget, orientation, tileKind, first, count] = process.argv.slice(2);
  console.log(JSON.stringify(eventsFrom(Number(side), Number(side) * Number(boardCount),
    mask, Number(budget), orientation === "wide", tileKind ?? "domino",
    first === undefined ? 0 : Number(first), count === undefined ? Infinity : Number(count))));
}
