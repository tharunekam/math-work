import fs from "node:fs";
import crypto from "node:crypto";

function add(a, b) {
  return Array.from({length: Math.max(a.length, b.length)}, (_, i) => (a[i] || 0n) + (b[i] || 0n));
}

function mul(a, b) {
  const result = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++) {
    for (let j = 0; j < b.length; j++) result[i + j] += a[i] * b[j];
  }
  return result;
}

function polynomial(source, env) {
  const tokens = source.match(/[0-9]+|[A-Za-z][A-Za-z0-9_]*|[+*()]/g) || [];
  if (tokens.join("") !== source.replace(/\s/g, "")) throw Error("Unsupported expression: " + source);
  let index = 0;
  function atom() {
    const token = tokens[index++];
    if (token === "(") {
      const value = sum();
      if (tokens[index++] !== ")") throw Error("Unbalanced expression: " + source);
      return value;
    }
    if (token && /^[0-9]+$/.test(token)) return [BigInt(token)];
    if (Object.hasOwn(env, token)) return env[token];
    throw Error("Unknown variable in " + source + ": " + token);
  }
  function product() {
    let v = atom();
    while (tokens[index] === "*") { index++; v = mul(v, atom()); }
    return v;
  }
  function sum() {
    let v = product();
    while (tokens[index] === "+") { index++; v = add(v, product()); }
    return v;
  }
  const v = sum();
  if (index !== tokens.length) throw Error("Trailing tokens in " + source);
  return v;
}

function theoremBodies(text, stem) {
  const parts = text.split(/(?=^private theorem |^theorem |^end )/m);
  return parts.flatMap(section => {
    const hit = section.match(new RegExp("^private theorem " + stem + "(\\d+) \\(t : ℕ\\)"));
    return hit ? [[Number(hit[1]), section]] : [];
  });
}

function environment(section) {
  const env = {t: [0n, 1n]};
  for (const m of section.matchAll(/^\s*let ([a-z]+) := (.+)$/gm)) env[m[1]] = polynomial(m[2], env);
  return env;
}

function checkIdentity(x, y, z, p) {
  for (const v of [x, y, z]) {
    if (v[0] <= 0n || v.some(c => c < 0n)) throw Error("Missing positivity for a polynomial denominator");
  }
  const left = mul([5n], mul(x, mul(y, z)));
  const right = mul(p, add(mul(y, z), add(mul(x, z), mul(x, y))));
  if (left.length !== right.length || left.some((n, i) => n !== right[i])) {
    throw Error("Polynomial coefficient mismatch");
  }
  return {degree: left.length - 1, coefficients_checked: left.length};
}

function audit(reducer, child) {
  const classes = theoremBodies(reducer, "class");
  const families = theoremBodies(child, "family");
  if (classes.length !== 16 || families.length !== 4) throw Error("Incomplete source inventory");
  const reports = [];
  for (const [j, section] of classes) {
    const env = environment(section);
    const arg = section.replace(/\s/g, "").match(/5\*x\*y\*z=\(([^)]+)\)\*\(y\*z\+x\*z\+x\*y\)/);
    if (!arg) throw Error("Unexpected source signature for modulo 17 class " + j);
    const p = polynomial(arg[1], env);
    if (p.length !== 2 || p[1] !== 278460n || p[0] !== BigInt(16380*j+1)) throw Error("Wrong CRT parameter");
    reports.push({family: "mod17-" + j, residue: Number(p[0]), modulus: Number(p[1]),
      ...checkIdentity(env.x, env.y, env.z, p)});
  }
  if (new Set(classes.map(([j]) => (16380*j+1) % 17)).size !== 16 ||
      classes.some(([j]) => (16380*j+1) % 17 === 1)) throw Error("Incorrect modulo 17 partition");

  const factors = [[210,193,1,4], [210,193,4,1], [70,199,1,9], [70,199,9,1]];
  for (const [j, section] of families) {
    const env = environment(section);
    const tuple = section.match(/refine ⟨([^,]+),\s*([^,]+),\s*([^,]+),\s*\?_/);
    if (!tuple || env.p.length !== 2) throw Error("Unexpected child source");
    const [base, prime, multiplier, offset] = factors[j-1];
    const modulus = base*prime;
    const allowed = [];
    for (let v = 0; v < modulus; v++) {
      if (v % base === 1 && (multiplier*v+offset) % prime === 0) allowed.push(v);
    }
    if (allowed.length !== 1 || BigInt(allowed[0]) !== env.p[0] || BigInt(modulus) !== env.p[1]) {
      throw Error("Wrong reciprocal residue for child " + j);
    }
    const witness = tuple.slice(1).map(s => polynomial(s, env));
    reports.push({family:"reciprocal-" + j, residue:allowed[0], modulus,
      ...checkIdentity(...witness, env.p)});
  }
  return {modulo17_families:classes.length, reciprocal_families:families.length,
    coefficient_equalities:reports.reduce((a, r) => a+r.coefficients_checked, 0),
    scope:"All coefficients checked over the natural-number polynomial semiring. Positive constant terms and nonnegative coefficients establish positivity for every natural parameter.",
    reports};
}
const paths = process.argv.slice(2);
if (paths.length !== 2) throw Error("Usage: node check-families.mjs <reduction.lean> <four-progressions.lean>");
const files = paths.map(path => fs.readFileSync(path));
const sha256 = file => crypto.createHash("sha256").update(file).digest("hex");
const expected = ["93f973eabbccb9c55d89a615281668f45f027bafc86dd4c7c6abe7e57517a197", "fa4a74fcd9deab28087436e7824e10addf25ee477cc84378bb01af6409b4707f"];
for (let i = 0; i < files.length; i++) if (sha256(files[i]) !== expected[i]) throw Error("Unexpected source hash: " + paths[i]);
console.log(JSON.stringify({source_sha256:expected, ...audit(...files.map(file => file.toString("utf8")))}, null, 2));
