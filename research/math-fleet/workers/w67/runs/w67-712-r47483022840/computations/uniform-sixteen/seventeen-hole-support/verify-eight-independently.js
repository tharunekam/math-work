"use strict";

// A K4-free ordinary 3-graph is stored by its vertex-mask triples.
function pop(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}
function masks(n, k) {
  return Array.from({length: 1 << n}, (_, m) => m).filter(m => pop(m) === k);
}
function code(n, edges) {
  const set = new Set(edges);
  let bits = 0n;
  masks(n, 3).forEach((t,i) => { if (set.has(t)) bits |= 1n << BigInt(i); });
  return bits.toString(16);
}
function isomorphic(n, left, right) {
  const degree = edges => Array.from({length: n}, (_,v) =>
    edges.filter(t => t & (1 << v)).length);
  const d = degree(left), e = degree(right), rightSet = new Set(right);
  const mapped = Array(1 << n).fill(0);
  function match(v, used) {
    if (v === n) return true;
    for (let j = 0; j < n; j++) {
      if ((used & (1 << j)) || d[v] !== e[j]) continue;
      for (let m = 0; m < (1 << v); m++) mapped[m | (1 << v)] = mapped[m] | (1 << j);
      if (left.some(t => t >= (1 << v) && t < (2 << v) && !rightSet.has(mapped[t]))) continue;
      if (match(v+1, used | (1 << j))) return true;
    }
    return false;
  }
  return match(0, 0);
}
function layer(n, parents, target) {
  const children = [];
  let labelled = 0;
  for (const old of parents) {
    const pairs = masks(n, 2);
    const forbidden = old.map(t => pairs.reduce((bits, p, i) =>
      ((p & t) === p ? bits | (1 << i) : bits), 0));
    const wanted = target - old.length;
    for (let link = 0; link < (1 << pairs.length); link++) {
      if (pop(link) !== wanted || forbidden.some(f => (f & link) === f)) continue;
      const child = old.concat(pairs.flatMap((p,i) => link & (1 << i) ? [p | (1 << n)] : []));
      // Each minimum-degree vertex gives a maximum deletion.
      // The chosen new vertex has degree wanted.
      if (Array.from({length:n},(_,v)=>child.filter(t => t & (1<<v)).length).some(d => d < wanted)) continue;
      labelled++;
      if (!children.some(other => isomorphic(n+1, child, other))) children.push(child);
    }
  }
  return {labelled, children};
}
// A row is any ordinary-link-independent destination set. Singles and the
// empty set produce no forks; replacing any singleton by the empty row
// preserves the fork count. Orientation is enforced by removing reverse arcs
// from all future rows, and the remaining row maxima upper-bound total forks.
function forkDecision(n, edges, target) {
  const rows = Array.from({length:n},(_,v) => {
    const vMask = 1 << v;
    const conflicts = edges.filter(t => t & vMask).map(t => t ^ vMask);
    return Array.from({length:1<<n},(_,m)=>m).filter(m =>
      !(m & vMask) && pop(m) !== 1 && conflicts.every(p => (p & m) !== p))
      .map(m => [m,pop(m)*(pop(m)-1)/2]).sort((a,b)=>b[1]-a[1]);
  });
  let nodes = 0;
  function decide(v, past, forks) {
    nodes++;
    if (v === n) return forks >= target;
    const possible = [];
    let cap = forks;
    for (let i = v; i < n; i++) {
      let forbidden = 0;
      for (let j = 0; j < v; j++) if (past[j] & (1 << i)) forbidden |= 1 << j;
      const domain = rows[i].filter(([m]) => !(m & forbidden));
      cap += domain[0][1];
      if (i === v) possible.push(...domain);
    }
    if (cap < target) return false;
    return possible.some(([m,f]) => decide(v+1,past.concat([m]),forks+f));
  }
  const exists = decide(0,[],0);
  return {exists,nodes};
}
function verify() {
  const four = [masks(4,3).slice(1)], stages = [];
  function extend(n,seeds,e) {
    const {labelled,children} = layer(n,seeds,e);
    stages.push({vertices:n+1,ordinary:e,labelled,types:children.length});
    return children;
  }
  const five=extend(4,four,7),six=extend(5,five,14),seven=extend(6,six,23);
  if (extend(6,six,24).length) throw Error("E24 on seven");
  const eight=extend(7,seven,36);
  if (eight.length !== 6) throw Error("eight-vertex list mismatch");
  const decisions = eight.map(edges => ({mask:code(8,edges),
    atMostOneHole:forkDecision(8,edges,19), twoHoles:forkDecision(8,edges,18)}));
  if (decisions.some(r=>r.atMostOneHole.exists || !r.twoHoles.exists)) throw Error("minimum holes");
  return {stages,decisions};
}

console.log(JSON.stringify(verify(),null,2));

