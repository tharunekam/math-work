/** Generate local product certificates for a family of strip images. */
export function productRecords(diagram, width, transitions) {
  const layers = Array.from({length: width}, () => []);
  const indices = Array.from({length: width}, () => new Map());
  const roots = [];
  const nodeCount = diagram.nodes();
  if (!Number.isSafeInteger(4 * nodeCount * nodeCount)) {
    throw new RangeError('Product node pairs exceed the exact integer range');
  }
  function visit(depth, src, dst, left, current) {
    if (src === 0) return 0;
    const key = 4 * (src * nodeCount + dst) + 2 * left + current;
    if (indices[depth].has(key)) return indices[depth].get(key);
    const links = [];
    for (const right of [0, 1]) {
      const emitted = left ^ (current | right);
      const target = diagram.child(dst, emitted);
      if (depth === 0) {
        if (src !== 1 || dst === 0 || target !== 1) {
          throw Error('One exterior choice is rejected at the terminal cell');
        }
        links.push(0);
      } else {
        if (dst === 0) throw Error('An admissible input is rejected');
        links.push(visit(depth - 1, diagram.child(src, right), target, current, right));
      }
    }
    const index = layers[depth].length;
    indices[depth].set(key, index);
    layers[depth].push({a:src, b:dst, l:left, c:current, links});
    return index;
  }
  for (const [src, dst, center] of transitions) {
    roots.push([0, 1].map(current => visit(
      width - 1, diagram.child(src, current), dst, center, current
    )));
  }
  return {levels:layers, roots, intern:layers.reduce((n, l) => n + l.length, 0)};
}

export function verifyProduct(diagram, width, transitions, cert) {
  if (cert.levels.length !== width || cert.roots.length !== transitions.length) {
    throw Error('Missing certificate layer or root');
  }
  function matches(record, src, dst, left, current) {
    return record && record.a === src && record.b === dst && record.l === left && record.c === current;
  }
  for (let depth = 0; depth < width; depth++) {
    for (const fact of cert.levels[depth]) {
      if (fact.a === 0) continue;
      if (fact.b === 0) throw Error('Rejected output node');
      for (const right of [0, 1]) {
        const value = fact.l ^ (fact.c | right);
        const output = diagram.child(fact.b, value);
        if (depth === 0) {
          if (fact.a !== 1 || output !== 1) throw Error('Bad terminal check');
        } else {
          const input = diagram.child(fact.a, right);
          if (input && !matches(cert.levels[depth - 1][fact.links[right]], input, output, fact.c, right)) {
            throw Error('Wrong lower-layer product witness');
          }
        }
      }
    }
  }
  for (const [i, [src, dst, center]] of transitions.entries()) {
    for (const current of [0, 1]) {
      const input = diagram.child(src, current);
      if (input && !matches(cert.levels[width - 1][cert.roots[i][current]], input, dst, center, current)) {
        throw Error('Wrong initial product witness');
      }
    }
  }
}
