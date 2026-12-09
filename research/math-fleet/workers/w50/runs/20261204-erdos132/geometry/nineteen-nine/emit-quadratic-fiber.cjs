'use strict';

function sparse(coefficients) {
  return '[' + coefficients.map((coefficient, i) => [2 ** i, BigInt(coefficient)])
    .filter(([, coefficient]) => coefficient !== 0n)
    .map(([key, coefficient]) => '(' + key + ', ' + coefficient + ')').join(', ') + ']';
}

function vector(values) {
  return '![' + values.map(value => Array.isArray(value) ? vector(value) : String(value)).join(', ') + ']';
}

function polynomial(coefficients) {
  let value = '(constant (' + coefficients.at(-1) + '))';
  for (let i = coefficients.length - 2; i >= 0; i--) {
    value = '(add (constant (' + coefficients[i] + ')) (mul variable ' + value + '))';
  }
  return value;
}

function realPolynomial(coefficients) {
  const terms = coefficients.map((coefficient, degree) => {
    if (BigInt(coefficient) === 0n) return null;
    return '(' + coefficient + ' : ℝ)' +
      (degree === 0 ? '' : degree === 1 ? '*t' : '*t^' + degree);
  }).filter(Boolean);
  return terms.join(' + ') || '(0 : ℝ)';
}

function emit(input, namespace = 'Erdos132.CoreTwentyNineQuadraticFiber') {
  if (!/^[A-Za-z0-9_.]+$/.test(namespace)) throw Error('invalid namespace');
  if (input.cases.length !== 343 || input.cases.some((item, i) =>
      item.triple.join('') !== [Math.floor(i / 49), Math.floor(i / 7) % 7, i % 7].join(''))) {
    throw Error('incomplete or unordered observer triples');
  }
  const survivors = input.cases.filter(item => item.kind === 'survivor').map(item => item.triple.join(''));
  if (survivors.length !== 2) throw Error('this emitter expects two surviving profiles');
  const rootExpression = realPolynomial(input.polynomial);
  const conclusion = survivors.map(digits => '(a = ' + digits[0] +
    ' ∧ b = ' + digits[1] + ' ∧ c = ' + digits[2] + ')').join(' ∨ ');
  const matrix = Array.from({length: 6}, () => Array(6).fill(0));
  let position = 0;
  for (let i = 0; i < 6; i++) {
    for (let j = i + 1; j < 6; j++) matrix[i][j] = matrix[j][i] = Number(input.coreWord[position++]);
  }
  const lines = [
    'import TrilaterationPolynomial', '',
    'namespace ' + namespace, '',
    'open Erdos132.ReflectedSparse Erdos132.TrilaterationPolynomial', '',
    'set_option maxHeartbeats 0',
    'set_option maxRecDepth 150000', '',
    'def at (t : ℝ) : Nat → ℝ := fun _ => t',
    'def variable : Poly := indeterminate 2', '',
    'def palettePolynomial : Fin 7 → Poly := ' + vector(input.palette.map(polynomial)), '',
    'def palette (t : ℝ) : Fin 7 → ℝ := ' + vector(input.palette.map(realPolynomial)), '',
    'def modulus : Poly := ' + polynomial(input.polynomial), '',
    'def core : Fin 6 → Fin 6 → Fin 7 := ' + vector(matrix), '',
    'def lastPin (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩', '',
    'def areaPolynomial : Poly := area (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)', '',
    'def normTest (a b c : Fin 7) : Poly :=',
    '  sub (mul areaPolynomial (palettePolynomial a))',
    '    (norm (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)',
    '      (sub (palettePolynomial a) (palettePolynomial b))',
    '      (sub (palettePolynomial a) (palettePolynomial c)))', '',
    'def spokeTest (a b c : Fin 7) (pin : Fin 3) (rank : Fin 7) : Poly :=',
    '  sub (spoke (palettePolynomial 0) (palettePolynomial 0) (palettePolynomial 2)',
    '    (sub (palettePolynomial a) (palettePolynomial b))',
    '    (sub (palettePolynomial a) (palettePolynomial c))',
    '    (palettePolynomial (core 0 (lastPin pin)))',
    '    (palettePolynomial (core 1 (lastPin pin)))',
    '    (palettePolynomial (core 2 (lastPin pin))))',
    '    (mul areaPolynomial (palettePolynomial rank))', '',
    'private theorem variable_value (t : ℝ) : eval (at t) variable = t := by',
    '  rw [variable, eval_variable, monomial_prime _ (by decide : Nat.Prime 2)]',
    '',
    'theorem palette_value (t : ℝ) (i : Fin 7) :',
    '    eval (at t) (palettePolynomial i) = palette t i := by',
    '  fin_cases i <;> dsimp [palettePolynomial, palette] <;>',
    '    simp only [eval_add, eval_sub, eval_mul, eval_constant, variable_value] <;> norm_num <;> ring', '',
    'theorem modulus_value (t : ℝ) : eval (at t) modulus = ' + rootExpression + ' := by',
    '  simp only [modulus, eval_add, eval_mul, eval_constant, variable_value] <;> norm_num <;> ring', ''
  ];
  function certificate(name, subject, data) {
    lines.push('private def ' + name + ' : NonzeroCertificate :=',
      '  { subject := ' + subject + ', modulus := modulus,',
      '    multiplier := ' + sparse(data.multiplier) + ',',
      '    correction := ' + sparse(data.correction) + ', scale := ' + data.constant + ' }',
      'private theorem ' + name + '_checked : ' + name + '.checked = true := by decide +kernel', '');
  }
  certificate('areaCertificate', 'areaPolynomial', input.areaCertificate);
  for (const item of input.cases) {
    const digits = item.triple.join('');
    const parameters = item.triple.join(' ');
    if (item.kind === 'norm') {
      certificate('norm' + digits, 'normTest ' + parameters, item.certificate);
    } else if (item.kind === 'spoke') {
      item.certificates.forEach((data, rank) => certificate('spoke' + digits + '_' + rank,
        'spokeTest ' + parameters + ' ' + (item.pin - 3) + ' ' + rank, data));
    }
  }
  lines.push(
    'theorem area_nonzero (t : ℝ) (root : ' + rootExpression + ' = 0) :',
    '    Erdos132.ScaledTrilateration.areaFactor (palette t 0) (palette t 0) (palette t 2) ≠ 0 := by',
    '  have polynomialRoot : eval (at t) modulus = 0 := by rw [modulus_value]; exact root',
    '  have result := NonzeroCertificate.nonzero areaCertificate areaCertificate_checked (at t) polynomialRoot',
    '  simpa only [areaCertificate, areaPolynomial, eval_area, palette_value] using result', '',
    'theorem classifies (a b c : Fin 7) (t : ℝ)',
    '    (root : eval (at t) modulus = 0)',
    '    (measuredNorm : eval (at t) (normTest a b c) = 0)',
    '    (measuredSpokes : ∀ pin : Fin 3, ∃ rank : Fin 7, eval (at t) (spokeTest a b c pin rank) = 0) :',
    '    ' + conclusion + ' := by',
    '  fin_cases a <;> fin_cases b <;> fin_cases c'
  );
  for (const item of input.cases) {
    const digits = item.triple.join('');
    if (item.kind === 'norm') {
      const name = 'norm' + digits;
      lines.push('  · exact False.elim (NonzeroCertificate.nonzero ' + name + ' ' +
        name + '_checked (at t) root measuredNorm)');
    } else if (item.kind === 'spoke') {
      lines.push('  · obtain ⟨rank, measured⟩ := measuredSpokes ' + (item.pin - 3), '    fin_cases rank');
      item.certificates.forEach((_, rank) => {
        const name = 'spoke' + digits + '_' + rank;
        lines.push('    · exact False.elim (NonzeroCertificate.nonzero ' + name + ' ' +
          name + '_checked (at t) root measured)');
      });
    } else {
      if (!survivors.includes(digits)) throw Error('unexpected survivor');
      lines.push('  · exact Or.' + (digits === survivors[0] ? 'inl' : 'inr') + ' ⟨rfl, rfl, rfl⟩');
    }
  }
  lines.push('', 'end ' + namespace, '',
    '#print axioms ' + namespace + '.palette_value',
    '#print axioms ' + namespace + '.modulus_value',
    '#print axioms ' + namespace + '.area_nonzero',
    '#print axioms ' + namespace + '.classifies', '');
  return lines.join('\n');
}

module.exports = {emit};
