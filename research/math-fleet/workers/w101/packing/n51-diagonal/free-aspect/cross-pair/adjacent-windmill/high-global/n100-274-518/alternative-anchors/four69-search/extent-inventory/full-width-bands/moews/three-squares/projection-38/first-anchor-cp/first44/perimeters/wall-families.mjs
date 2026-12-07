import {completeFrame} from "./complete-frame.mjs";

// The walls are listed along increasing x (horizontal) or increasing y (vertical).
export function wallPoses(labels, wall, side) {
  const result = [];
  for (let turns = 0; turns < 2 ** labels.length; turns++) {
    let pos = 0;
    const edge = [];
    for (let i = 0; i < labels.length; i++) {
      const k = labels[i];
      const tangential = k + ((turns >>> i) & 1);
      const normal = 2 * k + 1 - tangential;
      switch (wall) {
        case 0: edge.push([k, pos, 0, tangential, normal]); break;
        case 1: edge.push([k, side - normal, pos, normal, tangential]); break;
        case 2: edge.push([k, pos, side - normal, tangential, normal]); break;
        case 3: edge.push([k, 0, pos, normal, tangential]); break;
        default: throw new Error("invalid wall");
      }
      pos += tangential;
    }
    if (pos === side) result.push(edge);
  }
  return result;
}

export function searchWalls(walls, side, labels, hint, limit, propagate = null) {
  const banks = walls.map((labels, wall) => labels === null ? [[]] : wallPoses(labels, wall, side));
  const poses = [], occupied = new Map(), indices = [];
  let checked = 0, nodes = 0, maxNodes = 0, answer = null;
  const unresolved = [];

  function join(wall) {
    if (wall === 4) {
      checked++;
      const result = completeFrame(side, labels, poses, limit, hint, propagate);
      nodes += result.nodes;
      maxNodes = Math.max(maxNodes, result.nodes);
      if (result.cutoff) unresolved.push(indices.slice());
      answer = result.answer;
      return;
    }
    for (let i = 0; i < banks[wall].length && !answer; i++) {
      const added = [];
      let compatible = true;
      for (const tile of banks[wall][i]) {
        const same = occupied.get(tile[0]);
        if (same) {
          if (same.some((v, j) => v !== tile[j])) {
            compatible = false;
            break;
          }
          continue;
        }
        const [, x, y, w, h] = tile;
        if (poses.some(([, a, b, c, d]) => x < a + c && a < x + w && y < b + d && b < y + h)) {
          compatible = false;
          break;
        }
        occupied.set(tile[0], tile);
        poses.push(tile);
        added.push(tile[0]);
      }
      if (compatible) {
        indices.push(i);
        join(wall + 1);
        indices.pop();
      }
      for (const k of added.reverse()) {
        occupied.delete(k);
        poses.pop();
      }
    }
  }
  join(0);
  return {checked, nodes, maxNodes, unresolved, answer};
}

export const permutations = [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]];

export function orderedWalls(initial, index) {
  return initial.map(wall => {
    const p = permutations[index % 6];
    index = Math.floor(index / 6);
    return [wall[0], ...p.map(i => wall[1 + i]), wall[4]];
  });
}

export function exchangePairs(walls, labels) {
  const boundary = new Set(walls.flat()), pairs = [];
  const keys = [...labels].sort((a, b) => a - b);
  for (let i = 0; i < keys.length; i++) {
    for (let j = i + 1; j < keys.length; j++) {
      if (boundary.has(keys[i]) || boundary.has(keys[j])) pairs.push([keys[i], keys[j]]);
    }
  }
  return pairs;
}

export function exchangedWalls(initial, pairs, [i, j]) {
  const changes = [...pairs[i]];
  if (j !== -1) changes.push(...pairs[j]);
  if (new Set(changes).size !== changes.length) throw new Error("exchanges must be disjoint");
  return initial.map(wall => wall.map(k => {
    const pos = changes.indexOf(k);
    return pos < 0 ? k : changes[pos ^ 1];
  }));
}

export function* eligibleExchanges(initial, pairs, side) {
  function fits(walls) {
    return walls.every(wall => {
      const base = wall.reduce((n, k) => n + k, 0);
      return base <= side && side <= base + wall.length;
    });
  }
  for (let i = 0; i < pairs.length; i++) {
    if (fits(exchangedWalls(initial, pairs, [i, -1]))) yield [i, -1];
    for (let j = i + 1; j < pairs.length; j++) {
      if (pairs[i].some(k => pairs[j].includes(k))) continue;
      if (fits(exchangedWalls(initial, pairs, [i, j]))) yield [i, j];
    }
  }
}
