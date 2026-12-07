// Independent integer replay of the mixed Gram obstruction and a sharp four-site example.
function mixed(square) {
  const rows = [1, 2, 3], cols = [1, 2, 4];
  const [x, y, z] = rows.map(i => cols.map(j => square(0, i) + square(0, j) - square(i, j)));
  return x[0] * (y[1] * z[2] - y[2] * z[1]) -
    x[1] * (y[0] * z[2] - y[2] * z[0]) + x[2] * (y[0] * z[1] - y[1] * z[0]);
}
function verify() {
  const hist = new Map();
  for (let mask = 0; mask < 1024; mask++) {
    const square = (i, j) => {
      if (i === j) return 0;
      const hi = Math.max(i, j), lo = Math.min(i, j);
      return 1 + 2 * (1 & (mask >> (hi * (hi - 1) / 2 + lo)));
    };
    const d = mixed(square);
    if (d % 2 === 0) throw Error(`unexpected even minor in mask ${mask}`);
    hist.set(d, (hist.get(d) || 0) + 1);
  }
  const points = [[0,0],[1,0],[0,1],[1,-1]], squares = [];
  for (let i = 1; i < 4; i++) for (let j = 0; j < i; j++) {
    const a = points[i][0]-points[j][0], b = points[i][1]-points[j][1];
    squares.push(a*a+a*b+b*b);
  }
  if (squares.filter(n => n === 1).length !== 5 || squares.filter(n => n === 3).length !== 1)
    throw Error("sharpness witness failed");
  return {scale:1, residues: {diagonal:0,off_diagonal:1},
    template_mod_2:[[0,1,1],[1,0,1],[1,1,1]], five_variable_range:[1,3],
    labelled_five_site_tables:1024, exact_minor_histogram:Object.fromEntries([...hist].sort((a,b)=>a[0]-b[0])),
    lattice_form:"a^2+a*b+b^2",four_site_witness:points,witness_squared_distances:squares,
    scope:"Exact integer replay. Stock Lean grade of the general odd-square theorem is separate."};
}
console.log(JSON.stringify(verify(), null, 2));
