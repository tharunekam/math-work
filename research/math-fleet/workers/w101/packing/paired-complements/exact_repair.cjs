"use strict";

function freeRegions(side, pieces) {
  const board = new Int32Array(side * side).fill(-1);
  for (const [i, p] of pieces.entries()) {
    for (let y = p.y; y < p.y + p.height; y++) {
      for (let x = p.x; x < p.x + p.width; x++) {
        if (board[y * side + x] !== -1) throw Error("Initial rectangles overlap");
        board[y * side + x] = i;
      }
    }
  }
  const regions = pieces.map(p => ({area: p.width * p.height, x0: p.x, y0: p.y,
    x1: p.x + p.width, y1: p.y + p.height}));
  const todo = new Int32Array(board.length);
  for (let start = 0; start < board.length; start++) {
    if (board[start] !== -1) continue;
    const id = regions.length;
    let head = 0, tail = 1, x0 = side, x1 = 0, y0 = side, y1 = 0;
    board[start] = id;
    todo[0] = start;
    function add(i) {
      if (board[i] === -1) { board[i] = id; todo[tail++] = i; }
    }
    while (head < tail) {
      const cell = todo[head++], x = cell % side, y = Math.floor(cell / side);
      x0 = Math.min(x0, x); x1 = Math.max(x1, x + 1);
      y0 = Math.min(y0, y); y1 = Math.max(y1, y + 1);
      if (x > 0) add(cell - 1);
      if (x + 1 < side) add(cell + 1);
      if (y > 0) add(cell - side);
      if (y + 1 < side) add(cell + side);
    }
    regions.push({area: tail, x0, x1, y0, y1});
  }
  const neighbors = regions.map(() => new Set());
  function contact(a, b) {
    if (a !== b) { neighbors[a].add(b); neighbors[b].add(a); }
  }
  for (let i = 0; i < board.length; i++) {
    if (i % side) contact(board[i], board[i - 1]);
    if (i >= side) contact(board[i], board[i - side]);
  }
  return {regions, neighbors: neighbors.map(s => [...s]), board};
}

function tileRegion(rows, labels, area, longerSide, options = {}) {
  const {firstOnly = false, nodeLimit = Infinity} = options;
  const solutions = new Map();
  let nodes = 0, truncated = false;
  const entries = labels.map(k => ({k, length: longerSide(k), bit: 1n << BigInt(k - 1)}));
  const path = [];
  function dfs(freeArea, used) {
    if (++nodes > nodeLimit) { truncated = true; return true; }
    if (freeArea === 0) {
      solutions.set(used.toString(16), path.slice());
      return firstOnly;
    }
    let bottom = 0, top = rows.length - 1;
    while (rows[bottom] === 0n) bottom++;
    while (rows[top] === 0n) top--;
    let best = null;
    for (const [row, topAnchor] of [[bottom, false], [top, true]]) {
      const mask = rows[row];
      for (const rightAnchor of [false, true]) {
        const column = (rightAnchor ? mask : mask & -mask).toString(2).length - 1;
        const options = [];
        for (const e of entries) {
          if ((used & e.bit) || e.k * e.length > freeArea) continue;
          for (const [width, height] of [[e.k,e.length],[e.length,e.k]]) {
            const x = rightAnchor ? column + 1 - width : column;
            const y = topAnchor ? row + 1 - height : row;
            if (x < 0 || y < bottom || y + height > top + 1) continue;
            const bits = ((1n << BigInt(width)) - 1n) << BigInt(x);
            let fits = true;
            for (let j = y; j < y + height && fits; j++) fits = (rows[j] & bits) === bits;
            if (fits) options.push({k:e.k,x,y,width,height,bits,bit:e.bit});
          }
        }
        if (!options.length) return false;
        if (!best || options.length < best.length) best = options;
      }
    }
    for (const p of best) {
      for (let y = p.y; y < p.y + p.height; y++) rows[y] ^= p.bits;
      path.push({k:p.k,x:p.x,y:p.y,width:p.width,height:p.height});
      const done = dfs(freeArea - p.width * p.height, used | p.bit);
      path.pop();
      for (let y = p.y; y < p.y + p.height; y++) rows[y] ^= p.bits;
      if (done) return true;
    }
    return false;
  }
  dfs(area, 0n);
  return {solutions, nodes, truncated};
}

function isolatedHoles(side, pieces, labels, longerSide) {
  const graph = freeRegions(side, pieces);
  const result = [];
  for (let id = pieces.length; id < graph.regions.length; id++) {
    const {area, x0, x1, y0, y1} = graph.regions[id];
    const rows = Array(y1 - y0).fill(0n);
    for (let y = y0; y < y1; y++) {
      for (let x = x0; x < x1; x++) {
        if (graph.board[y * side + x] === id) rows[y - y0] |= 1n << BigInt(x - x0);
      }
    }
    const solved = tileRegion(rows, labels.filter(k => k * longerSide(k) <= area),
      area, longerSide);
    const neighbors = graph.neighbors[id].map(i => pieces[i].k).sort((a, b) => a - b);
    result.push({area, x0, x1, y0, y1, neighbors, nodes: solved.nodes,
      fill_masks: [...solved.solutions.keys()]});
  }
  return result;
}

function minimumRepairs(holes, missing) {
  const missingMask = missing.reduce((s, k) => s | 1n << BigInt(k - 1), 0n);
  const required = holes.map(h => [
    ...h.neighbors.map(k => 1n << BigInt(k - 1)),
    ...h.fill_masks.map(s => BigInt("0x" + s) & ~missingMask)
  ]);
  const bitCount = v => {
    let n = 0; while (v) { v &= v - 1n; n++; } return n;
  };
  const seen = new Set(), solutions = new Set();
  let best = Infinity;
  function dfs(changed) {
    if (seen.has(changed)) return;
    seen.add(changed);
    const size = bitCount(changed);
    if (size > best) return;
    const unsatisfied = required.filter(clause => !clause.some(mask => (mask & changed) === mask));
    if (!unsatisfied.length) {
      if (size < best) { best = size; solutions.clear(); }
      solutions.add(changed.toString(16));
      return;
    }
    if (size === best) return;
    const next = unsatisfied.reduce((a,b) => a.length < b.length ? a : b);
    for (const mask of next) dfs(changed | mask);
  }
  dfs(0n);
  return {minimum:best, masks:[...solutions], nodes:seen.size};
}

function candidateReleases(holes, missing, pieces, radius) {
  const missingMask = missing.reduce((mask,k) => mask | 1n << BigInt(k-1),0n);
  const bits = pieces.map(p => 1n << BigInt(p.k - 1));
  const clauses = holes.map(h => [...h.neighbors.map(k => 1n << BigInt(k - 1)),
    ...h.fill_masks.map(s => BigInt("0x" + s) & ~missingMask)]);
  const seen = new Set(), result = new Set();
  function count(mask) {
    let n = 0; while (mask) {mask &= mask - 1n; n++;} return n;
  }
  function extend(i, mask, need) {
    if (!need) {result.add(mask); return;}
    for (let j = i; j + need <= bits.length; j++) {
      if (!(mask & bits[j])) extend(j + 1, mask | bits[j], need - 1);
    }
  }
  function visit(mask) {
    if (seen.has(mask)) return;
    seen.add(mask);
    const size = count(mask);
    if (size > radius) return;
    const unsat = clauses.filter(c => !c.some(v => (v & mask) === v));
    if (!unsat.length) {extend(0, mask, radius - size); return;}
    if (size === radius) return;
    const next = unsat.reduce((a,b) => a.length < b.length ? a : b);
    for (const add of next) visit(mask | add);
  }
  visit(0n);
  return result;
}

function repairAtRadius(initial, holes, radius, longerSide) {
  const {side, pieces, missing} = initial;
  const graph = freeRegions(side, pieces), n = pieces.length;
  const bits = pieces.map(p => 1n << BigInt(p.k - 1));
  const baseRows = Array(side).fill((1n << BigInt(side)) - 1n);
  const occupancy = pieces.map(p => ((1n << BigInt(p.width)) - 1n) << BigInt(p.x));
  for (let i = 0; i < n; i++) {
    const p = pieces[i];
    for (let y = p.y; y < p.y + p.height; y++) baseRows[y] ^= occupancy[i];
  }
  const released = candidateReleases(holes, missing, pieces, radius);
  let geometryChecks = 0, geometryNodes = 0, assignmentPrunes = 0, attempted = 0;
  for (const mask of released) {
    attempted++;
    const movable = pieces.map((_,i) => (mask & bits[i]) !== 0n);
    const labels = [...missing, ...pieces.filter((_,i) => movable[i]).map(p=>p.k)];
    const active = graph.regions.map((_,i) => i >= n || movable[i]);
    const areas = [];
    for (let i = 0; i < active.length; i++) {
      if (!active[i]) continue;
      const todo = [i];
      let head = 0, area = 0, x0 = side, x1 = 0, y0 = side, y1 = 0;
      active[i] = false;
      while (head < todo.length) {
        const j = todo[head++], r = graph.regions[j];
        area += r.area;
        x0 = Math.min(x0,r.x0); x1 = Math.max(x1,r.x1);
        y0 = Math.min(y0,r.y0); y1 = Math.max(y1,r.y1);
        for (const neighbor of graph.neighbors[j]) {
          if (active[neighbor]) {active[neighbor] = false; todo.push(neighbor);}
        }
      }
      areas.push({area, width:x1-x0, height:y1-y0});
    }
    function possible({area,width,height}) {
      // Eligible shapes fitting the bounding box must have a subset of this area.
      const sizes = labels.filter(k => Math.min(width,height) >= k &&
        Math.max(width,height) >= longerSide(k)).map(k => k*longerSide(k));
      if (sizes.reduce((s,v)=>s+v,0) < area) return false;
      let reachable = new Set([0]);
      for (const size of sizes) {
        const add = [];
        for (const subtotal of reachable) {
          if (subtotal + size === area) return true;
          if (subtotal + size < area) add.push(subtotal + size);
        }
        for (const a of add) reachable.add(a);
      }
      return false;
    }
    if (areas.length > 1 && !areas.every(possible)) {assignmentPrunes++; continue;}
    const rows = baseRows.slice();
    for (let i = 0; i < n; i++) {
      if (!movable[i]) continue;
      const p = pieces[i];
      for (let y = p.y; y < p.y + p.height; y++) rows[y] |= occupancy[i];
    }
    geometryChecks++;
    const solved = tileRegion(rows, labels, labels.reduce((a,k)=>a+k*longerSide(k),0),
      longerSide, {firstOnly:true});
    geometryNodes += solved.nodes;
    if (solved.solutions.size) {
      const witness = [...pieces.filter((_,i)=>!movable[i]), ...solved.solutions.values().next().value];
      return {radius, candidates:released.size, attempted, assignmentPrunes, geometryChecks, geometryNodes, witness};
    }
  }
  return {radius,candidates:released.size,attempted,assignmentPrunes,geometryChecks,geometryNodes,witness:null};
}

module.exports = {freeRegions, tileRegion, isolatedHoles, minimumRepairs, repairAtRadius};
if (require.main === module) {
  const fs = require("node:fs");
  const {verify, longerSide} = require("../n48-28-196/search_maxrects.cjs");
  const [input, name, radiusText, output] = process.argv.slice(2);
  const radius = Number(radiusText);
  const report = JSON.parse(fs.readFileSync(input, "utf8"));
  const initial = (report.results || [report]).find(r => r.name === name);
  if (!initial || !Number.isInteger(radius) || radius < 0 || radius > initial.pieces.length || !output) {
    throw Error("Usage: node exact_repair.cjs INPUT CASE_NAME RADIUS OUTPUT");
  }
  const longer = k => longerSide(k, "domino");
  verify(initial.tiles, initial.side, initial.pieces, false, "domino");
  const holes = isolatedHoles(initial.side, initial.pieces, initial.tiles, longer);
  const result = repairAtRadius(initial, holes, radius, longer);
  if (result.witness) verify(initial.tiles, initial.side, result.witness, true, "domino");
  fs.writeFileSync(output, JSON.stringify({name, holes, result}, null, 2) + "\n");
}
