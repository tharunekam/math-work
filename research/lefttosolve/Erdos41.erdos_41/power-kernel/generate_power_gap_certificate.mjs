// Regenerate PowerGapCertificate.lean without trusting the generation script.
// The pinned kernel separately checks the local child list, all arithmetic
// comparisons, and the assembled result at every generated declaration.

function buildTree() {
  const horizon = 22;
  const cache = new Map();

  function visit(remaining, gap, numerator) {
    const key = [remaining, gap, numerator].join('/');
    if (cache.has(key)) return cache.get(key);

    const children = [];
    const distinct = new Set();
    const absolute = numerator < 0n ? -numerator : numerator;

    if (remaining > 0) {
      for (let nextGap = gap; nextGap < horizon; ++nextGap) {
        const powerOfTwo = 2n ** BigInt(nextGap);
        const lift = 3n ** BigInt(nextGap - gap);
        if (2n * BigInt(remaining) * powerOfTwo <= absolute * lift) break;

        for (const sign of [-1n, 1n]) {
          const childNumerator = numerator * lift + sign * powerOfTwo;
          const childKey = [nextGap, childNumerator].join('/');
          if (childNumerator === 0n || distinct.has(childKey)) continue;
          distinct.add(childKey);
          children.push(visit(remaining - 1, nextGap, childNumerator));
        }
      }
    }

    const count = 1 + children.reduce((total, child) => total + child.count, 0);
    const node = {remaining, gap, numerator, children, count};
    cache.set(key, node);
    return node;
  }

  const root = visit(5, 0, 1n);
  if (root.count !== 3779 || cache.size !== 2251) {
    throw Error('unexpected gap search tree');
  }
  return root;
}

function render(root) {
  let output = 'module\nprelude\npublic import PowerGapDefs\n\n' +
    '@[expose] public section\nnamespace Erdos41.PowerGapCertificate\n' +
    'open PowerGapTable\n\n';
  let nextId = 0;
  const names = new Map();
  const literal = value => value < 0n ? '(' + value + ')' : String(value);

  function emit(node) {
    if (names.has(node)) return names.get(node);

    // Small subtrees reduce directly. Larger ones reuse the preceding local theorems and check
    // their complete list of child labels at this node.
    const reuse = node.count > 35 ? node.children.map(emit) : [];
    const name = 'node' + nextId++;
    names.set(node, name);
    const args = node.remaining + ' ' + node.gap + ' ' + literal(node.numerator);
    output += 'private theorem ' + name + ' : table ' + args + '=true := by\n';

    if (reuse.length === 0) {
      output += '  decide +kernel\n\n';
      return name;
    }

    const labels = node.children.map(child =>
      '(' + child.gap + ',' + literal(child.numerator) + ')'
    ).join(',');
    output += '  apply combine ' + (node.remaining-1) + ' ' + node.gap +
      ' ' + literal(node.numerator) + ' [' + labels + '] (by decide +kernel)\n';
    output += '  intro v hv\n';
    output += '  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv\n';
    output += '  rcases hv with ' + reuse.map(() => 'rfl').join('|') + '\n';
    for (const childName of reuse) output += '  · exact ' + childName + '\n';
    output += '\n';
    return name;
  }

  const rootName = emit(root);
  output += 'theorem root : table 5 0 1=true := ' + rootName + '\n\n';
  output += 'end Erdos41.PowerGapCertificate\n';
  output += '#print axioms Erdos41.PowerGapCertificate.root\n';
  return output;
}

process.stdout.write(render(buildTree()));
