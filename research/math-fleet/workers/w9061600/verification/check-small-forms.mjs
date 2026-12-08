// Reproduce all reduced quadratic-form obstructions with exact integers.
const rows = [];
for (let a = -9n; a <= 9n; a++) {
  if (a === 0n) continue;
  const abs = x => x < 0n ? -x : x;
  for (let b = -4n; b <= 4n; b++) {
    if (2n * abs(b) > abs(a) || (b*b - 82n) % a !== 0n) continue;
    const real = b**3n + 246n*b;
    const imag = 3n*b*b + 82n;
    const surviving = [];
    for (let k = -6n; k <= 6n; k++) {
      for (let h = -61n; h <= 61n; h++) {
        if (abs(h*h - 82n*k*k) !== abs(a**3n)) continue;
        if ((h*real + 82n*k*imag) % (a**3n) !== 0n) continue;
        if ((h*imag + k*real) % (a**3n) !== 0n) continue;
        surviving.push([Number(h), Number(k)]);
      }
    }
    rows.push({ a: Number(a), b: Number(b), c: Number((b*b-82n)/a), surviving });
  }
}
if (rows.length !== 16 || rows.some(r => (r.surviving.length > 0) !== (Math.abs(r.a) === 1))) {
  throw Error("Unexpected reduced form or surviving coefficient pair");
}
console.log(JSON.stringify(rows, null, 2));
