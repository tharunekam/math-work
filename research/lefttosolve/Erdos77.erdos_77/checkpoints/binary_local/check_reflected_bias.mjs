function verify() {
  const result = [];
  const pop = x => {
    let size = 0;
    for (; x; x &= x - 1) size++;
    return size;
  };
  for (let n = 1; n <= 4; n++) {
    const words = 1 << n, families = 1 << words, full = words - 1;
    const elig = [];
    let equalQuarter = 0;
    for (let f = 1; f < families; f++) {
      let commonRed = n, commonBlue = n;
      for (let x = 0; x < words; x++) if ((f >>> x) & 1) {
        for (let y = 0; y <= x; y++) if ((f >>> y) & 1) {
          commonRed = Math.min(commonRed,pop(x & y));
          commonBlue = Math.min(commonBlue,pop(full ^ (x | y)));
        }
      }
      if (!commonRed || !commonBlue) continue;
      const size = pop(f);
      if (4*n*n*size > words*(n+1-commonRed)*(n+1-commonBlue)) throw Error('uniform product bound');
      if (4*size === words) equalQuarter++;
      elig.push(f);
    }
    let tested = 0, reflectedEquality = 0, oneMeasureAboveQuarter = 0;
    const total = 4 ** n;
    for (let biasCode = 0; biasCode < 3 ** n; biasCode++) {
      const weights = [], reflected = [];
      for (let x = 0; x < words; x++) {
        let code = biasCode, mass = 1;
        for (let i = 0; i < n; i++) {
          const a = (code % 3) + 1;
          code = Math.floor(code / 3);
          mass *= (x >>> i) & 1 ? a : 4 - a;
        }
        weights[x] = mass;
        reflected[full ^ x] = mass;
      }
      for (const f of elig) {
        let P = 0, Q = 0;
        for (let x = 0; x < words; x++) if ((f >>> x) & 1) {
          P += weights[x]; Q += reflected[x];
        }
        const gap = total - P - Q;
        if (gap < 0 || 4*P*Q > gap*gap) throw Error('reflected square root tradeoff');
        if (16*P*Q > total*total) throw Error('reflected product bound');
        if (4*P*Q === gap*gap) reflectedEquality++;
        if (4*P > total || 4*Q > total) oneMeasureAboveQuarter++;
        tested++;
      }
    }
    result.push({bits:n,all_families:families,nonempty_two_sided_families:elig.length,
      uniform_quarter_equalities:equalQuarter,bias_vectors:3**n,weighted_tests:tested,
      reflected_square_root_equalities:reflectedEquality,either_measure_above_one_quarter:oneMeasureAboveQuarter});
  }
  return result;
}

console.log(JSON.stringify(verify(), null, 2));
