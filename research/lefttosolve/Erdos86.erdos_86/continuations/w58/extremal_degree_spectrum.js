"use strict";

function replay() {
  function insist(condition, description) {
    if (!condition) throw new Error(description);
  }
  function pop(x) {
    let count = 0;
    while (x) { x &= x - 1; count++; }
    return count;
  }
  function* allGraphs(n) {
    const v = 1 << n, bits = Array.from({length: v}, () => Array(n));
    let edges = 0;
    for (let i = 0; i < n; i++) for (let x = 0; x < v; x++) {
      if (!(x & (1 << i))) bits[x][i] = bits[x ^ (1 << i)][i] = 1 << edges++;
    }
    const faces = [];
    for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) {
      for (let x = 0; x < v; x++) if (!(x & ((1 << i) | (1 << j)))) {
        faces.push(bits[x][i] | bits[x ^ (1 << j)][i] | bits[x][j] | bits[x ^ (1 << i)][j]);
      }
    }
    for (let graph = 0; graph < (1 << edges); graph++) {
      if (faces.some(face => (graph & face) === face)) continue;
      yield bits.map(row => row.reduce((s, bit, i) => s | ((graph & bit) ? 1 << i : 0), 0));
    }
  }
  function checkSquareRoots(lhs, first, second) {
    const [[l, ld], [a, ad], [b, bd]] = [lhs, first, second].map(r => r.map(BigInt));
    const residual = l*ad*bd - a*ld*bd - b*ld*ad;
    insist(a >= 0n && b >= 0n && l >= 0n, "squared norm signs");
    insist(residual <= 0n || residual**2n <= 4n*a*b*ld**2n*ad*bd, "low Fourier bound");
  }
  const caps = [];
  for (let n = 1; n <= 3; n++) {
    let max = 0;
    for (const rows of allGraphs(n)) max = Math.max(max, rows.reduce((a,r) => a + pop(r), 0));
    caps[n] = [max, n*(1 << n)];
  }
  function audit(n) {
    const v = 1 << n, labels = Array.from({length:v}, (_,i) => i);
    const axes = labels.slice(0,n), subsets = Array.from({length:n+1}, (_,m) => labels.filter(s => pop(s) === m));
    const characters = labels.map(a => labels.map(x => pop(a & x) % 2 ? -1 : 1));
    const sum = xs => xs.reduce((a,b) => a+b, 0);
    let count = 0;
    for (const rows of allGraphs(n)) {
      count++;
      const deg = rows.map(pop), total = sum(deg), rootRaw = sum(deg.map(d => d*(n-d)));
      const w = characters.map(cs => sum(cs.map((s,x) => s*deg[x])));
      const walshVariance = sum(w.slice(1).map(z => z*z));
      const gi = axes.map(i => sum(deg.map((d,x) => (d-deg[x^(1<<i)])**2)));
      for (const i of axes) {
        const mass = sum(labels.filter(a => a & (1<<i)).map(a => w[a]**2));
        insist(v*gi[i] === 4*mass, "one-axis Poincare identity");
      }
      for (let m = 1; m <= n; m++) {
        const masks = subsets[m], B = masks.length, L = 1 << m;
        const [capN, capD] = caps[m];
        let sumProjection = 0, sampleRaw = 0, faceSum = 0, faceSecond = 0;
        for (const s of masks) {
          const outside = v-1-s, ds = rows.map(row => pop(row & s));
          sampleRaw += sum(ds.map((d,x) => (n*d-m*deg[x])**2));
          let projected = 0;
          for (const y of labels) if (!(y & s)) {
            const roots = labels.filter(x => (x & outside) === y);
            const ambient = sum(roots.map(x => deg[x])), face = sum(roots.map(x => ds[x]));
            insist(face*capD <= capN*L*m, "actual face density");
            projected += (v*ambient-total*L)**2;
            faceSum += face;
            faceSecond += face*face;
          }
          const gsum = sum(axes.filter(i => s & (1<<i)).map(i => gi[i]));
          insist(4*L*v*walshVariance - 4*projected <= L*v*v*gsum, "slice Poincare");
          sumProjection += projected;
        }
        const weighted = sum(labels.slice(1).map(a =>
          masks.filter(s => !(s & a)).length * w[a]**2));
        insist(sumProjection === L*v*weighted, "Fourier projection identity");
        insist(sampleRaw*(n-1) === B*m*(n-m)*rootRaw, "without-replacement variance");
        insist(faceSum*n === total*B*m, "unbiased face densities");
        insist(faceSecond*n*capD <= total*capN*B*L*m*m, "face second moment");
        checkSquareRoots([weighted,B*(v*n)**2], [
          total*(capN*v*n-total*capD), (v*n)**2*capD
        ], [(n-m)*rootRaw,m*(n-1)*v*n*n]);
      }
      const delta = labels.map(s => sum(rows.map((row,x) =>
        (n*pop(row & s)-pop(s)*deg[x])**2)));
      const maxDelta = Math.max(...delta);
      for (const s of labels) {
        const m = pop(s);
        for (const b of labels) if ((b & s) === b) {
          const u = pop(b), vMask = s ^ b, vSize = pop(vMask);
          const section = sum(labels.slice(1).filter(a => (a & s) === b).map(a => w[a]**2));
          if (u) insist(section*u*u <= v*maxDelta, "section with prescribed ones");
          if (vSize) {
            const selected = sum(rows.map(row => pop(row & vMask)));
            const [capN,capD] = caps[vSize];
            const den = v*vSize;
            checkSquareRoots([section,(v*n)**2],
              [maxDelta,v*n*n*vSize*vSize],
              [selected*(capN*den-selected*capD),den*den*capD]);
          }
        }
        for (const phase of labels) {
          let diff = 0, parityNorm = 0;
          for (const x of labels) {
            let newSigns = 0;
            for (const i of axes) if (!(s & (1 << i))) {
              newSigns += (pop(x & ~(1 << i)) + ((phase >> i) & 1)) % 2 ? -1 : 1;
            }
            const oldSigns = 2*pop(rows[x] & s)-m;
            diff += (n*(oldSigns+newSigns)-m*(2*deg[x]-n))**2;
            parityNorm += newSigns**2;
          }
          insist(parityNorm === v*(n-m), "parity row orthogonality");
          checkSquareRoots([diff,v*n**4],[4*maxDelta,v*n**4],[n-m,n*n]);
        }
      }
      const retained = axes.map(i => sum(rows.map(s => (s>>i) & 1)));
      const rowVariance = sum(retained.map(u => u*(v-u)));
      insist(n*rowVariance <= total*(n*v-total), "mean row variance");
      for (let j = 1; j <= n; j++) {
        const high = sum(labels.filter(a => pop(a) >= j).map(a => w[a]**2));
        insist(high <= (n-j)*rowVariance, "high Fourier bound");
      }
    }
    return {dimension:n, square_free_graphs:count, cap_raw:caps[n],
      projection_and_low_frequency_tests:count*n, high_frequency_tests:count*n,
      axis_poincare_identities:count*n, conditional_poincare_bounds:count*(v-1),
      nontrivial_fourier_sections:count*(3**n-1), all_mask_phase_couplings:count*v*v};
  }
  return {arithmetic:"integer counts; BigInt for squared radical comparisons", dimensions:[audit(2),audit(3)]};
}

console.log(JSON.stringify(replay(), null, 2));
