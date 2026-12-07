/** Intersect the origin intervals forced by complete tilings of individual free row/column spans. */
export function forcedSpanChoices(side, poses, remaining, rows, columns, sumsFor, cap = 105) {
  const coordinates = new Map();
  const cache = new Map();
  function required(width) {
    if (cache.has(width)) return cache.get(width);
    const result = [];
    for (const k of remaining) {
      if (k > width) break;
      const others = sumsFor(k);
      if ((others >> BigInt(width)) & 1n) continue;
      const turns = [0,1].filter(turn => k+turn <= width &&
        ((others >> BigInt(width-k-turn)) & 1n));
      result.push([k, turns]);
    }
    cache.set(width, result);
    return result;
  }
  for (const [axis,slabs] of [[0,rows],[1,columns]]) {
    for (const {y,top,free} of slabs) for (const [a,b] of free) {
      if (b-a > cap) continue;
      for (const [k,turns] of required(b-a)) {
        if (!coordinates.has(k)) coordinates.set(k, [0,1].map(turn =>
          [0,side-k-turn,0,side-k-1+turn]));
        const ranges = coordinates.get(k);
        for (const turn of [0,1]) {
          const v = ranges[turn];
          if (!v) continue;
          const tangentialTurn = axis ? 1-turn : turn;
          if (!turns.includes(tangentialTurn)) {ranges[turn] = null; continue;}
          const tangential = k+tangentialTurn, normal = 2*k+1-tangential;
          const tangent = 2*axis, perp = 2-2*axis;
          v[tangent] = Math.max(v[tangent], a);
          v[tangent+1] = Math.min(v[tangent+1], b-tangential);
          v[perp] = Math.max(v[perp], top-normal);
          v[perp+1] = Math.min(v[perp+1], y);
          if (v[0]>v[1] || v[2]>v[3]) ranges[turn] = null;
        }
        if (!ranges[0] && !ranges[1]) return {impossible:true};
      }
    }
  }
  let best = null;
  for (const [k,ranges] of coordinates) {
    const count = ranges.reduce((n,v) => n + (v ? (v[1]-v[0]+1)*(v[3]-v[2]+1) : 0), 0);
    if (count>36) continue;
    const choices = [];
    for (const turn of [0,1]) {
      const v = ranges[turn];
      if (!v) continue;
      const w=k+turn, h=k+1-turn;
      for(let x=v[0];x<=v[1];x++) for(let y=v[2];y<=v[3];y++) {
        if (!poses.some(([,a,b,c,d]) => x<a+c && a<x+w && y<b+d && b<y+h))
          choices.push([k,x,y,w,h]);
      }
    }
    if (!choices.length) return {impossible:true};
    if (!best || choices.length<best.length) best=choices;
  }
  return {best};
}
