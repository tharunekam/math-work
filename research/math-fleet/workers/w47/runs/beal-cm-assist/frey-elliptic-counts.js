// Exact binary-field counts for both elliptic quotients of the even-Y Frey fibre.
// Run with node frey-elliptic-counts.js. All enumerations are exhaustive.
function binaryField(degree) {
  const size = 2 ** degree;
  for (let modulus = size + 1; modulus < 2*size; modulus += 2) {
    const log = new Int32Array(size);
    log.fill(-1);
    const exp = new Int32Array(2*(size-1));
    let value = 1, length = 0;
    while (log[value] === -1) {
      log[value] = length;
      exp[length++] = value;
      value *= 2;
      if (value >= size) value ^= modulus;
    }
    if (value !== 1 || length !== size-1) continue;
    for (let i = length; i < exp.length; ++i) exp[i] = exp[i-length];
    const mul = (x,y) => x && y ? exp[log[x]+log[y]] : 0;
    const inv = x => { if (!x) throw Error("division by zero"); return exp[length-log[x]]; };
    return {size, modulus, mul, inv, primitiveCubeRoot:exp[length/3]};
  }
  throw Error("No primitive binary polynomial of degree "+degree);
}
function count(degree) {
  const {size,modulus,mul,inv,primitiveCubeRoot:c} = binaryField(degree);
  const roots = new Uint8Array(size);
  for (let z=0;z<size;++z) ++roots[mul(z,z)^z];
  const cube = x => mul(mul(x,x),x);
  const c2 = mul(c,c);
  if ((c2^c)!==1) throw Error("primitive cube root");
  let curve=2, first=1, second=1, bruteCurve=2, bruteFirst=1, bruteSecond=1;
  let quotientPairs=0;
  for (let u=0;u<size;++u) {
    const b=cube(u)^1;
    curve += b ? roots[inv(mul(b,b))] : 1;
    for (const d of [c2,c]) {
      const n = u ? roots[u^d^mul(d,inv(u))] : 1;
      if(d===c2) first+=n; else second+=n;
    }
    if (size<=256) for (let y=0;y<size;++y) {
      const yy=mul(y,y), uy=mul(u,y), uu=mul(u,u);
      if ((yy^mul(b,y))===1) ++bruteCurve;
      if ((yy^uy)===(cube(u)^mul(c2,uu)^mul(c2,u))) ++bruteFirst;
      if ((yy^uy)===(cube(u)^mul(c,uu)^mul(c,u))) ++bruteSecond;
    }
  }
  // Sum of the fibre cardinalities above all finite q except the common pole.
  // Each term checks the Artin-Schreier three-double-cover identity at that q.
  for (let q=0;q<size;++q) {
    if(q===1) continue;
    const a=inv(q^1)^mul(c2,q);
    if(roots[q]*roots[a] !== roots[q]+roots[a]+roots[q^a]-2) throw Error("fibre identity");
    quotientPairs+=roots[q]*roots[a];
  }
  if(quotientPairs+3!==curve || first!==second || curve!==first+second-size-1) throw Error("quotient count");
  if(size<=256 && (bruteCurve!==curve || bruteFirst!==first || bruteSecond!==second)) throw Error("direct count");
  return {degree,fieldSize:size,primitivePolynomial:modulus,primitiveCubeRoot:c,
    originalCurve:curve,ellipticQuotients:[first,second],directDoubleLoop:size<=256};
}
function run() {
  const results=[];
  let s0=2,s1=-1;
  for(let k=1;k<=8;++k) {
    const result=count(2*k);
    if(result.ellipticQuotients[0]!==result.fieldSize+1-s1 || result.originalCurve!==result.fieldSize+1-2*s1)
      throw Error("independent Frobenius recurrence");
    results.push({...result,ellipticFrobeniusPowerSum:s1});
    [s0,s1]=[s1,-s1-4*s0];
  }
  return results;
}

console.log(JSON.stringify(run(), null, 2));
