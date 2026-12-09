const modulus = 625;
const mod = x => ((x % modulus) + modulus) % modulus;
const mul = (a, b) => {
  const out = Array(a.length + b.length - 1).fill(0);
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) out[i+j] = mod(out[i+j]+a[i]*b[j]);
  }
  return out;
};
const evaluate = (coeffs, x) => coeffs.reduceRight((acc, c) => mod(acc*x+c), 0);
let seed = 9061636;
const random = () => (seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0);
let cases = 0;
let rootsChecked = 0;
for (let sample = 0; sample < 64; sample++) {
  const polynomial = [5*(random()%125), mod(-1+5*(random()%125)),
    5*(random()%125), 5*(random()%125), 5*(random()%125), 1];
  for (let u = 0; u < modulus; u += 5) {
    const tail = [];
    for (let j = 0; j <= 5; j++) tail[j] = mod(polynomial[j]+u*(tail[j-1]||0));
    const lead = tail[5];
    if (lead % 5 !== 1) throw new Error("The leading coefficient ceased to be a unit");
    const norm = [...polynomial, mod(-u*lead)];
    const factor = mul([1,mod(-u)],tail);
    if (factor.some((c,j) => c !== norm[j])) throw new Error("Norm factorization failed");
    const roots = [];
    for (let x = 0; x < modulus; x++) if (evaluate(tail,x) === 0) roots.push(x);
    if (roots.length !== 5 || new Set(roots.map(x=>x%5)).size !== 5) {
      throw new Error("The simple branch roots did not lift uniquely");
    }
    let product = [lead];
    for (const root of roots) product = mul(product,[mod(-root),1]);
    if (product.some((c,j) => c !== tail[j])) throw new Error("The full tail splitting failed");
    cases++;
    rootsChecked += roots.length;
  }
}
const receipt = {modulus, cases, rootsChecked,
  conclusions:["integral degree-six norm factorization","five unique lifted roots",
    "pairwise distinct branch residues","exact degree-five tail factorization"],
  kind:"deterministic finite-ring regression; Lean kernel checking is separate"};

console.log(JSON.stringify(receipt,null,2));
