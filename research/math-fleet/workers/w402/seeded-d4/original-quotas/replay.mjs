import {verifiedBoards} from '../forbidden/independent.mjs';
import {readFileSync} from 'node:fs';

export function verifyOldQuotas(boards, observeCompletion) {
  function population(mask) {
    let size = 0;
    while (mask) {
      size++;
      mask &= mask - 1;
    }
    return size;
  }

  function eligibleOld(graph, pivot) {
    const degrees = graph.map(population);
    let high = 0;
    for (let j = 2; j < graph.length; j++) if (degrees[j] >= 4) high |= 1 << j;
    let eligible = 0;
    for (let j = 2; j < graph.length; j++) {
      if (j === pivot || (graph[pivot] & (1 << j))) continue;
      if (degrees[j] >= 3 && (graph[j] & (high | 3))) continue;
      eligible |= 1 << j;
    }
    function excludePathEndpoints(vertex, used, depth) {
      const neighbors = graph[vertex] & ~used;
      if (depth === 2 || depth === 6 || depth === 14) eligible &= ~neighbors;
      if (depth === 14) return;
      for (let rest = neighbors; rest && eligible; rest &= rest - 1) {
        const bit = rest & -rest;
        excludePathEndpoints(31 - Math.clz32(bit), used | bit, depth + 1);
      }
    }
    excludePathEndpoints(pivot, 1 << pivot, 0);
    return eligible;
  }

  function canMeetOriginalQuotas(initial) {
    const marked = initial[0] && initial[1] && population(initial[0]) === 2 && population(initial[1]) === 2;
    if (!marked || initial.length > 21) throw Error('unexpected marked diagram');
    const pivots = initial.map((row, i) => i).filter(i => i >= 2 && population(initial[i]) < 3);
    const initialAvailable = new Map(pivots.map(i => [i,population(eligibleOld(initial,i))]));
    pivots.sort((i,j) => initialAvailable.get(i) - initialAvailable.get(j) ||
      population(initial[i]) - population(initial[j]));
    let calls = 0;
    function search(graph) {
      calls++;
      const degrees = graph.map(population);
      let high = 0;
      for (let j = 2; j < graph.length; j++) if (degrees[j] >= 4) high |= 1 << j;
      for (let j = 2; j < graph.length; j++) if (degrees[j] >= 4 && (graph[j] & (high | 3))) return false;
      let pivot = -1, smallestSlack = Infinity, initialTargets = 0;
      for (const i of pivots) {
        const missing = 3 - degrees[i];
        if (missing <= 0) continue;
        const targets = eligibleOld(graph,i);
        const slack = population(targets) - missing;
        if (slack + 21 - graph.length < 0) return false;
        if (slack < smallestSlack) {
          pivot = i;
          smallestSlack = slack;
          initialTargets = targets;
        }
      }
      if (pivot < 0) {
        if (observeCompletion) observeCompletion(graph.slice());
        return true;
      }
      function completePivot(board, lower, missing) {
        if (!missing) return search(board);
        const targets = eligibleOld(board,pivot) & initialTargets;
        const choices = [];
        for (let j = lower; j < board.length; j++) if (targets & (1 << j)) choices.push(j);
        if (board.length < 21) choices.push(board.length);
        let possible = false;
        for (const neighbor of choices) {
          const next = board.slice();
          if (neighbor === next.length) next.push(0);
          next[pivot] |= 1 << neighbor;
          next[neighbor] |= 1 << pivot;
          if (completePivot(next, neighbor + 1, missing - 1)) {
            possible = true;
            if (!observeCompletion) return true;
          }
        }
        return possible;
      }
      return completePivot(graph, 2, 3 - degrees[pivot]);
    }
    const possible = search(initial);
    return {possible,calls};
  }

  const results = boards.map(row => canMeetOriginalQuotas(row.g));
  const rejected = results.flatMap((r,i) => r.possible ? [] : [i]);
  const rejectedSet = new Set(rejected), frontier = [];
  let skipBelow = Infinity, retained = 0;
  for (let i = 0; i < boards.length; i++) {
    if (boards[i].depth > skipBelow) continue;
    skipBelow = Infinity;
    retained++;
    if (rejectedSet.has(i)) {
      skipBelow = boards[i].depth;
      frontier.push(i);
    }
  }
  return {original_boards:boards.length, rejected, frontier, retained, tests:results.reduce((n,r)=>n+r.calls,0), maximum_single_board_tests:Math.max(...results.map(r=>r.calls))};
}

const expected = JSON.parse(readFileSync(new URL('./result.json', import.meta.url),'utf8'));
const measured = verifyOldQuotas(verifiedBoards);
if (JSON.stringify(measured) !== JSON.stringify(expected)) throw Error('original-quota search changed');
console.log(JSON.stringify({original_boards:measured.original_boards, rejected:measured.rejected.length, frontier:measured.frontier.length, retained:measured.retained, tests:measured.tests, maximum:measured.maximum_single_board_tests},null,2));
