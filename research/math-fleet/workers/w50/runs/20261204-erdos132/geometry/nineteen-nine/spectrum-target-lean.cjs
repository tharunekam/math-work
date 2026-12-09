'use strict';

const gram = require('./gram-span-certificates.cjs');

function packWord(word) {
  return Array.from(word, Number).reduce((packed, color, i) =>
    packed + (BigInt(color) << BigInt(3 * i)), 0n);
}

function packedMinor(term) {
  return [term.base, ...term.rows, ...term.columns].reduce((packed, vertex, i) =>
    packed + (BigInt(vertex) << BigInt(4 * i)), 0n);
}

function factorsOf(key, colors) {
  const factors = [];
  for (let color = 0; color < colors; color++) {
    while (key % gram.primeKeys[color] === 0) {
      factors.push(color);
      key /= gram.primeKeys[color];
    }
  }
  if (key !== 1) throw Error('unsupported monomial key');
  return factors;
}

function expression(target, colors, reflected) {
  const terms = target.map(([key, coefficient]) => {
    const variables = factorsOf(key, colors).map(color =>
      reflected ? '(indeterminate (primeKey ' + color + '))' : '(x ' + color + ')');
    let product = variables.length ? variables[0] : reflected ? '(constant 1)' : '(1 : ℝ)';
    for (const variable of variables.slice(1)) {
      product = reflected ? '(mul ' + product + ' ' + variable + ')' : '(' + product + ' * ' + variable + ')';
    }
    return reflected ? '(mul (constant ' + coefficient + ') ' + product + ')' :
      '((' + coefficient + ' : ℝ) * ' + product + ')';
  });
  if (!terms.length) return reflected ? '(constant 0)' : '(0 : ℝ)';
  return terms.slice(1).reduce((total, term) =>
    reflected ? '(add ' + total + ' ' + term + ')' : '(' + total + ' + ' + term + ')', terms[0]);
}

function emit(equations, namespace) {
  if (!/^[A-Za-z0-9_.]+$/.test(namespace)) throw Error('invalid namespace');
  const lines = [
    'import SpectrumGeometry',
    '',
    'namespace ' + namespace,
    '',
    'open Erdos132.ReflectedSparse Erdos132.ReflectedPattern Erdos132.ReflectedSpectrum',
    'open Erdos132.PlanarGram',
    '',
    'set_option maxHeartbeats 0',
    'set_option maxRecDepth 150000',
    ''
  ];
  const exports = [];
  for (const record of equations) {
    if (!gram.verifyTarget(record)) throw Error('invalid spectrum target');
    const name = record.name[0].toUpperCase() + record.name.slice(1);
    if (!/^[A-Za-z0-9]+$/.test(name)) throw Error('invalid equation name');
    const data = gram.gramRows(record.word, record.sites, record.colors);
    const raw = new Map(data.rows.map(row => [
      JSON.stringify([row.base, row.rows, row.columns]), gram.sparseRow(data, row.coefficients)
    ]));
    const word = '0x' + packWord(record.word).toString(16);
    const codes = record.terms.map(term => '0x' + packedMinor(term).toString(16));
    const factors = '[' + record.nonzeroFactors.map(([a, b]) => '(' + a + ', ' + b + ')').join(', ') + ']';
    lines.push('namespace ' + name, '',
      'private abbrev tbl := table ' + record.sites + ' ' + record.colors + ' ' + word,
      'private def codes : List Nat := [' + codes.join(', ') + ']',
      'private def bank : List Poly := codes.map (minor tbl)', '',
      'def target : Poly := ' + expression(record.target, record.colors, true), '');
    record.terms.forEach((term, i) => {
      const polynomial = raw.get(JSON.stringify([term.base, term.rows, term.columns]));
      lines.push('private theorem minor_' + i + ' : bank.getD ' + i + ' [] = ' +
        gram.leanPolynomial(polynomial) + ' := by decide +kernel');
    });
    const length = record.terms.length;
    lines.push('', 'private def tail_' + length + ' : List (Nat × Poly) := []',
      'private theorem value_' + length + ' : weighted bank tail_' + length + ' = [] := rfl');
    let total = new Map();
    for (let i = length - 1; i >= 0; i--) {
      const term = record.terms[i];
      const weight = new Map(term.weight.map(([key, value]) => [key, BigInt(value)]));
      const polynomial = raw.get(JSON.stringify([term.base, term.rows, term.columns]));
      total = gram.addWeightedPolynomial(total, gram.multiplySparse(weight, polynomial), 1n);
      const literal = gram.leanPolynomial(weight);
      lines.push(
        'private def tail_' + i + ' : List (Nat × Poly) := (' + i + ', ' + literal + ') :: tail_' + (i + 1),
        'private theorem value_' + i + ' : weighted bank tail_' + i + ' = ' +
          gram.leanPolynomial(total) + ' := by',
        '  change add (mul ' + literal + ' (bank.getD ' + i + ' [])) (weighted bank tail_' + (i + 1) + ') = _',
        '  rw [minor_' + i + ', value_' + (i + 1) + '] <;> decide +kernel'
      );
    }
    lines.push('', 'def equation : Equation :=',
      '  { target := target, scale := ' + record.scale + ', nonzeroFactors := ' + factors + ',',
      '    combination := tail_0 }', '',
      'private theorem equation_checked : equation.checked bank = true := by',
      '  change (decide ((' + record.scale + ' : Int) ≠ 0) && isZero (sub',
      '    (mul (constant ' + record.scale + ') (mul target (product primeKey ' + factors + ')))',
      '    (weighted bank tail_0))) = true',
      '  rw [value_0] <;> decide +kernel', '',
      'def system : System :=',
      '  { palette := ' + record.colors + ', word := ' + word + ', codes := codes, equations := [equation] }', '',
      'theorem checked : system.checkedAt ' + record.sites + ' = true := by',
      '  change (system.factorBounds && (equation.checked bank && true)) = true',
      '  rw [equation_checked] <;> decide +kernel', '',
      'theorem target_value (x : Fin ' + record.colors + ' → ℝ) :',
      '    eval (assign x) target = ' + expression(record.target, record.colors, false) + ' := by',
      '  simp only [target, eval_add, eval_mul, eval_constant,',
      Array.from({length: record.colors}, (_, i) =>
        '    key_value (by decide : ' + record.colors + ' ≤ 8) x (' + i + ' : Fin ' + record.colors + ')')
        .join(',\n') + ']',
      '  norm_num <;> ring', '',
      'theorem forced (p : Fin ' + record.sites + ' → Plane) (hp : Function.Injective p)',
      '    (x : Fin ' + record.colors + ' → ℝ) (hx : Function.Injective x)',
      '    (measured : ∀ i j, i < j → sqDist (p i) (p j) =',
      '      x (colour (k := ' + record.colors + ') ' + word + ' i j)) :',
      '    ' + expression(record.target, record.colors, false) + ' = 0 := by',
      '  have nonzero := Erdos132.PatternSoundness.colour_ne_zero p hp _ x measured (by decide +kernel)',
      '  have all := System.realizationAt (s := system) (n := ' + record.sites + ')',
      '    (by decide) checked p x hx nonzero measured',
      '  have result := all equation (by simp only [system, List.mem_singleton])',
      '  change eval (assign x) target = 0 at result',
      '  rw [target_value] at result',
      '  exact result', '',
      'end ' + name, '',
      '#print axioms ' + name + '.checked',
      '#print axioms ' + name + '.target_value',
      '#print axioms ' + name + '.forced', '');
    exports.push(namespace + '.' + name + '.checked',
      namespace + '.' + name + '.target_value', namespace + '.' + name + '.forced');
  }
  lines.push('end ' + namespace, '');
  return {source: lines.join('\n'), exports};
}

module.exports = {emit};
