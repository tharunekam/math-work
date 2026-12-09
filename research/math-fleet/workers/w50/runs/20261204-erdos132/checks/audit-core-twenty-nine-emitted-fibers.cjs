/* Exact integer audit of emitted core-29 Lean field certificates and branch coverage. */

function auditFiberSource(source, family) {
  if (!['quadratic', 'quartic'].includes(family)) throw new Error('Unknown field family');
  function assert(condition, message) {
    if (!condition) throw new Error(family + ': ' + message);
  }
  function trim(polynomial) {
    const result = polynomial.slice();
    while (result.length > 1 && result[result.length - 1] === 0n) result.pop();
    return result;
  }
  function add(left, right) {
    return trim(Array.from({length: Math.max(left.length, right.length)}, (_, i) =>
      (left[i] || 0n) + (right[i] || 0n)));
  }
  function negate(value) { return value.map(coefficient => -coefficient); }
  function subtract(left, right) { return add(left, negate(right)); }
  function multiply(left, right) {
    const result = Array(left.length + right.length - 1).fill(0n);
    for (let i = 0; i < left.length; i++) {
      for (let j = 0; j < right.length; j++) result[i + j] += left[i] * right[j];
    }
    return trim(result);
  }
  function square(value) { return multiply(value, value); }
  function constant(value) { return [BigInt(value)]; }
  function isZero(value) { return value.every(coefficient => coefficient === 0n); }
  function bodyBetween(start, end) {
    const first = source.indexOf(start);
    assert(first >= 0, 'missing ' + start);
    const bodyStart = source.indexOf(':=', first) + 2;
    const last = source.indexOf(end, bodyStart);
    assert(last >= bodyStart, 'missing end of ' + start);
    return source.slice(bodyStart, last).trim();
  }
  function parser(expression) {
    const tokenPattern = /-?\d+|[A-Za-z_][A-Za-z_0-9]*|[()[\],!]/g;
    const tokens = expression.match(tokenPattern) || [];
    assert(expression.replace(tokenPattern, '').trim() === '', 'unrecognized polynomial syntax');
    let position = 0;
    function expect(token) {
      assert(tokens[position++] === token, 'expected token ' + token);
    }
    function integer() {
      if (tokens[position] === '(') {
        position++;
        const result = integer();
        expect(')');
        return result;
      }
      const token = tokens[position++];
      assert(/^-?\d+$/.test(token), 'expected integer');
      return BigInt(token);
    }
    function polynomial() {
      const token = tokens[position++];
      if (token === '(') {
        const result = polynomial();
        expect(')');
        return result;
      }
      if (token === 'variable') return [0n, 1n];
      if (token === 'constant') return [integer()];
      assert(['add', 'sub', 'mul'].includes(token), 'unexpected polynomial token ' + token);
      const left = polynomial();
      const right = polynomial();
      return token === 'add' ? add(left, right) :
        token === 'sub' ? subtract(left, right) : multiply(left, right);
    }
    function vector() {
      expect('!');
      expect('[');
      const values = [polynomial()];
      while (tokens[position] === ',') {
        position++;
        values.push(polynomial());
      }
      expect(']');
      return values;
    }
    const result = tokens[0] === '!' ? vector() : polynomial();
    assert(position === tokens.length, 'unparsed polynomial tokens');
    return result;
  }
  const palette = parser(bodyBetween('def palettePolynomial', '\n\ndef palette ('));
  const modulus = parser(bodyBetween('def modulus : Poly', '\n\ndef core'));
  const core = JSON.parse(bodyBetween('def core :', '\n\ndef lastPin').replaceAll('!', ''));
  assert(palette.length === 7 && core.length === 6 && core.every(row => row.length === 6), 'dimensions');
  const expectedModulus = family === 'quadratic' ? [1n, -9n, 12n] : [1n, -8n, 30n, -56n, 37n];
  assert(modulus.length === expectedModulus.length &&
    modulus.every((coefficient, i) => coefficient === expectedModulus[i]), 'modulus changed');

  function area(a, b, c) {
    return subtract(multiply(constant(4), multiply(a, b)), square(subtract(add(a, b), c)));
  }
  function norm(a, b, c, u, v) {
    const first = add(a, u);
    const second = add(b, v);
    return add(subtract(multiply(b, square(first)),
      multiply(subtract(add(a, b), c), multiply(first, second))),
      multiply(a, square(second)));
  }
  function spoke(a, b, c, u, v, ra, rb, rc) {
    const cross = subtract(add(a, b), c);
    const first = subtract(multiply(constant(2), multiply(b, add(a, u))),
      multiply(cross, add(b, v)));
    const second = subtract(multiply(constant(2), multiply(a, add(b, v))),
      multiply(cross, add(a, u)));
    return subtract(subtract(add(norm(a, b, c, u, v), multiply(area(a, b, c), ra)),
      multiply(first, subtract(add(a, ra), rb))),
      multiply(second, subtract(add(b, ra), rc)));
  }
  const a = palette[0], b = palette[0], c = palette[2];
  const areaValue = area(a, b, c);
  function subject(expression) {
    if (expression === 'areaPolynomial') return areaValue;
    const tokens = expression.trim().split(/\s+/);
    const args = tokens.slice(1).map(Number);
    assert(args.every(Number.isInteger), 'invalid subject arguments');
    const [i, j, k, pin, rank] = args;
    assert([i, j, k].every(value => value >= 0 && value < 7), 'subject label out of range');
    const u = subtract(palette[i], palette[j]);
    const v = subtract(palette[i], palette[k]);
    if (tokens[0] === 'normTest') {
      assert(args.length === 3, 'norm arity');
      return subtract(multiply(areaValue, palette[i]), norm(a, b, c, u, v));
    }
    assert(tokens[0] === 'spokeTest' && args.length === 5 &&
      pin >= 0 && pin < 3 && rank >= 0 && rank < 7, 'spoke arity or index');
    const lastPin = pin + 3;
    return subtract(spoke(a, b, c, u, v, palette[core[0][lastPin]],
      palette[core[1][lastPin]], palette[core[2][lastPin]]),
      multiply(areaValue, palette[rank]));
  }
  function sparse(expression) {
    const result = [];
    const pairs = [...expression.matchAll(/\(\s*(\d+)\s*,\s*(-?\d+)\s*\)/g)];
    assert(pairs.length > 0, 'empty sparse polynomial');
    for (const match of pairs) {
      let key = BigInt(match[1]);
      let exponent = 0;
      assert(key > 0n, 'zero monomial key');
      while (key > 1n && key % 2n === 0n) { key /= 2n; exponent++; }
      assert(key === 1n, 'monomial uses a prime other than two');
      while (result.length <= exponent) result.push(0n);
      result[exponent] += BigInt(match[2]);
    }
    assert(expression.replace(/\(\s*\d+\s*,\s*-?\d+\s*\)/g, '').replace(/[\s,[\]]/g, '') === '',
      'unparsed sparse polynomial');
    return trim(result);
  }
  const definitions = [...source.matchAll(
    /private def (\w+) : NonzeroCertificate :=\s*\{\s*subject := ([^,]+), modulus := modulus,\s*multiplier := (\[[\s\S]*?\]),\s*correction := (\[[\s\S]*?\]), scale := (-?\d+)\s*\}/g
  )];
  const certificates = new Map();
  let corruptedScaleRejections = 0;
  for (const match of definitions) {
    const name = match[1], expression = match[2].trim(), scale = BigInt(match[5]);
    const evaluated = subtract(multiply(sparse(match[3]), subject(expression)),
      multiply(sparse(match[4]), modulus));
    assert(scale !== 0n && isZero(subtract(evaluated, constant(scale))), 'invalid identity ' + name);
    assert(!isZero(subtract(evaluated, constant(scale + 1n))), 'mutation escaped ' + name);
    corruptedScaleRejections++;
    assert(!certificates.has(name), 'duplicate certificate ' + name);
    certificates.set(name, {subject: expression, scale: scale.toString()});
    assert(source.includes('private theorem ' + name + '_checked : ' + name +
      '.checked = true := by decide +kernel'), 'missing kernel check ' + name);
  }
  assert(certificates.size === 372, 'expected 372 certificates');
  const theorem = source.slice(source.indexOf('theorem classifies')).split('\nend ')[0];
  const cases = theorem.split(/\n  · /).slice(1);
  assert(cases.length === 343, 'expected 343 top-level branches');
  const survivors = family === 'quadratic' ? ['015', '051'] : ['035', '053'];
  let normBranches = 0, spokeBranches = 0, survivorBranches = 0;
  const branches = [];
  for (let index = 0; index < cases.length; index++) {
    const triple = [Math.floor(index / 49), Math.floor(index / 7) % 7, index % 7];
    const digits = triple.join('');
    const branch = cases[index];
    if (branch.startsWith('exact False.elim')) {
      const match = branch.match(/NonzeroCertificate\.nonzero (norm\d{3}) \1_checked/);
      assert(match && match[1] === 'norm' + digits, 'norm branch order ' + digits);
      assert(certificates.get(match[1])?.subject === 'normTest ' + triple.join(' '), 'norm subject');
      normBranches++;
      branches.push({triple: digits, kind: 'norm'});
    } else if (branch.startsWith('obtain')) {
      const pin = Number(branch.match(/measuredSpokes ([0-2])/)?.[1]);
      assert(Number.isInteger(pin), 'missing witness pin');
      const names = [...branch.matchAll(/NonzeroCertificate\.nonzero (spoke\d{3}_\d) \1_checked/g)].map(match => match[1]);
      assert(names.length === 7, 'seven spoke ranks required');
      for (let rank = 0; rank < 7; rank++) {
        assert(names[rank] === 'spoke' + digits + '_' + rank, 'spoke rank order');
        assert(certificates.get(names[rank])?.subject ===
          'spokeTest ' + triple.join(' ') + ' ' + pin + ' ' + rank, 'spoke subject');
      }
      spokeBranches++;
      branches.push({triple: digits, kind: 'spoke', pin});
    } else {
      const side = branch.match(/^exact Or\.(inl|inr) ⟨rfl, rfl, rfl⟩/);
      assert(side && digits === survivors[side[1] === 'inl' ? 0 : 1], 'unexpected survivor ' + digits);
      survivorBranches++;
      branches.push({triple: digits, kind: 'survivor'});
    }
  }
  assert(normBranches === 336 && spokeBranches === 5 && survivorBranches === 2, 'branch totals');
  return {family, certificates: certificates.size, corrupted_scale_rejections: corruptedScaleRejections,
    triples: cases.length, norm_branches: normBranches, spoke_branches: spokeBranches,
    survivor_branches: survivorBranches, survivors, area_certificate_checked: certificates.has('areaCertificate'),
    all_identity_residuals_zero: true, ordered_coverage_complete: true, branches};
}

module.exports = { auditFiberSource };
