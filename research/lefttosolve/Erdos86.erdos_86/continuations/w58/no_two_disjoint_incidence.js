'use strict';

// Complete finite exclusions used by the common-axis reduction.
// Edge slots are axis-major, lower endpoints increasing in binary order.
// The solver accepts only square totals 0, 1, 3 and at most two empty
// squares at any vertex. No connectivity or saturation assumption is used.

function verify(condition, message) {
  if (!condition) throw new Error(message);
}

function cube(n) {
  const size = 1 << n;
  const edges = [];
  const edgeIds = new Map();
  for (let i = 0; i < n; ++i) {
    for (let x = 0; x < size; ++x) {
      if (x & (1 << i)) continue;
      edgeIds.set(i * size + x, edges.length);
      edges.push([x, x ^ (1 << i), i]);
    }
  }
  const id = (x, i) => edgeIds.get(i * size + (x & ~(1 << i)));
  const faces = [];
  const corners = [];
  for (let i = 0; i < n; ++i) {
    for (let j = i + 1; j < n; ++j) {
      for (let x = 0; x < size; ++x) {
        if (x & ((1 << i) | (1 << j))) continue;
        faces.push([id(x, i), id(x, j), id(x ^ (1 << i), j), id(x ^ (1 << j), i)]);
        corners.push([x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)]);
      }
    }
  }
  return { n, size, edges, faces, corners, id };
}

function verifyWitness(c, values, prescribed) {
  const b = new Int8Array(c.size);
  const histogram = [0, 0, 0, 0, 0];
  for (let f = 0; f < c.faces.length; ++f) {
    const total = c.faces[f].reduce((sum, e) => sum + values[e], 0);
    verify(total === 0 || total === 1 || total === 3, 'invalid face in candidate');
    ++histogram[total];
    if (total === 0) for (const x of c.corners[f]) ++b[x];
  }
  verify(b.every(value => value <= 2), 'invalid empty incidence in candidate');
  for (const [x, i, j] of prescribed) {
    for (const e of [c.id(x, i), c.id(x, j), c.id(x ^ (1 << i), j), c.id(x ^ (1 << j), i)]) {
      verify(values[e] === 0, 'prescribed empty face is not empty');
    }
  }
  return {
    mask: values.reduce((mask, value, e) => mask | (BigInt(value) << BigInt(e)), 0n).toString(16),
    retainedEdges: values.reduce((sum, value) => sum + value, 0),
    faceHistogram: histogram,
    emptyIncidences: Array.from(b)
  };
}

function exclude(n, nodeLimit, prescribed) {
  const c = cube(n);
  let nodes = 0;
  let limitReached = false;

  function search(values) {
    if (++nodes > nodeLimit) {
      limitReached = true;
      return null;
    }

    let changed = true;
    while (changed) {
      changed = false;
      // These snapshot counts give necessary conditions under the current
      // partial assignment. Later updates only restrict its completions.
      const counts = c.faces.map(face => {
        let ones = 0;
        let unknown = 0;
        for (const e of face) {
          if (values[e] < 0) ++unknown;
          else ones += values[e];
        }
        return { ones, unknown };
      });

      const b = new Int8Array(c.size);
      for (let f = 0; f < c.faces.length; ++f) {
        if (counts[f].ones !== 0 || counts[f].unknown !== 0) continue;
        for (const x of c.corners[f]) {
          if (++b[x] > 2) return null;
        }
      }

      for (let f = 0; f < c.faces.length; ++f) {
        const { ones, unknown } = counts[f];
        const possible = [];
        const zeroAllowed = (unknown === 0 && ones === 0) ||
          !c.corners[f].some(x => b[x] === 2);
        for (const total of [0, 1, 3]) {
          if ((total !== 0 || zeroAllowed) && total >= ones && total <= ones + unknown) {
            possible.push(total - ones);
          }
        }
        if (possible.length === 0) return null;
        // Force a value only when every completion of this constraint
        // assigns that value to every still-unassigned edge in its face.
        if (unknown && possible.length === 1 &&
            (possible[0] === 0 || possible[0] === unknown)) {
          const nextValue = Number(possible[0] !== 0);
          for (const e of c.faces[f]) {
            if (values[e] < 0) {
              values[e] = nextValue;
              changed = true;
            }
          }
        }
      }
    }

    let edge = -1;
    let best = Infinity;
    for (const face of c.faces) {
      const unknown = face.filter(e => values[e] < 0);
      if (unknown.length && unknown.length < best) {
        best = unknown.length;
        edge = unknown[0];
      }
    }
    if (edge < 0) return Array.from(values);

    for (const value of [1, 0]) {
      const next = values.slice();
      next[edge] = value;
      const answer = search(next);
      if (answer !== null || limitReached) return answer;
    }
    return null;
  }

  const initial = new Int8Array(c.edges.length).fill(-1);
  for (const [x, i, j] of prescribed) {
    verify(0 <= x && x < c.size && 0 <= i && i < j && j < n, 'invalid prescribed face');
    for (const e of [c.id(x, i), c.id(x, j), c.id(x ^ (1 << i), j), c.id(x ^ (1 << j), i)]) {
      initial[e] = 0;
    }
  }
  const answer = search(initial);
  const result = {
    dimension: n,
    prescribedEmptyFaces: prescribed.map(([root, i, j]) => ({ root, axes: [i, j] })),
    vertices: c.size,
    edges: c.edges.length,
    geometricSquares: c.faces.length,
    nodeLimit,
    nodes,
    limitReached,
    outcome: answer !== null ? 'SAT' : limitReached ? 'UNKNOWN' : 'UNSAT'
  };
  if (answer !== null) result.witness = verifyWitness(c, answer, prescribed);
  return result;
}

const cases = [
  exclude(4, 20000, [[0, 0, 1], [0, 2, 3]]),
  exclude(5, 20000, [[0, 0, 1], [16, 2, 3]])
];
verify(cases.every(result => result.outcome === 'UNSAT' && !result.limitReached),
  'the normalized exclusions were not both completed');
console.log(JSON.stringify({
  format: 'no-two-disjoint-incidence-v1',
  constraints: {
    permittedFaceTotals: [0, 1, 3],
    maximumEmptyFacesPerVertex: 2,
    additionalConnectivityRequirement: false,
    additionalSaturationRequirement: false
  },
  cases
}, null, 2));
