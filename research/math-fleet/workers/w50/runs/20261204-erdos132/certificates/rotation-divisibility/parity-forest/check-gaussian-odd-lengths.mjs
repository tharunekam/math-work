// Breadth-first search the Gaussian quotient with a parity bit. The first return to zero with odd parity gives the shortest odd relation.
const audit = function audit() {
  const facts = [];
  let cases = 0,
    bipartite = 0,
    sharp = 0,
    maxNorm = 0,
    maxLength = 0,
    states = 0;
  const mod = (a, n) => (a % n + n) % n;
  for (let a = -16; a <= 16; a++)
    for (let b = -16; b <= 16; b++) {
      const n = a * a + b * b;
      if (n < 2) continue;
      const stepX = [a, -a, b, -b],
        stepY = [-b, b, a, -a];
      const queue = [
          [0, 0, 0, 0]
        ],
        seen = new Set([0]);
      let computedGirth = null;
      for (let i = 0; i < queue.length; i++) {
        const [x, y, p, d] = queue[i];
        if (!x && !y && p) {
          computedGirth = d;
          break
        }
        for (let k = 0; k < 4; k++) {
          const X = mod(x + stepX[k], n),
            Y = mod(y + stepY[k], n),
            P = 1 - p,
            key = 2 * (n * X + Y) + P;
          if (!seen.has(key)) {
            seen.add(key);
            queue.push([X, Y, P, d + 1])
          }
        }
      }
      states += seen.size;
      let expectedGirth = (Math.abs(a + b) % 2) ? Math.abs(a) + Math.abs(b) : null;
      if (expectedGirth !== computedGirth) throw Error('wrong quotient odd girth');
      cases++;
      if (computedGirth === null) bipartite++;
      else {
        sharp++;
        maxLength = Math.max(maxLength, computedGirth)
      }
      maxNorm = Math.max(maxNorm, n);
      if (a >= 12 && a < 15 && b >= 10 && b <= 12) facts.push({
        a,
        b,
        n,
        odd_girth: computedGirth
      })
    }
  return {
    gaussian_ideals_up_to_associates_not_divided_out: cases,
    even_norm_no_odd_loop: bipartite,
    finite_exact_odd_girth: sharp,
    maximum_ideal_norm: maxNorm,
    maximum_finite_odd_girth: maxLength,
    visited_states: states,
    selected_examples: facts
  }
};
console.log(JSON.stringify(audit(), null, 2));
