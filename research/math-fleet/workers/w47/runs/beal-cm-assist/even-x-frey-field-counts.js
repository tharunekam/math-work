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
function countEvenX(degree) {
  const {size,modulus,mul,inv,primitiveCubeRoot:d}=binaryField(degree);
  const roots=new Uint8Array(size);
  const square=x=>mul(x,x), cube=x=>mul(square(x),x);
  for(let z=0;z<size;++z) ++roots[square(z)^z];
  let original=2, artinSchreier=1, first=1, second=1, fibreCover=1;
  let directOriginal=2, directFirst=1, directSecond=1;
  for(let x=0;x<size;++x) {
    const x3=cube(x), x5=mul(square(square(x)),x);
    original += x3 ? roots[mul(x,inv(square(x3)))] : 1;
    artinSchreier+=roots[x5];
    const a=x3^mul(d,x), b=x3^mul(d^1,x);
    first+=roots[a]; second+=roots[b];
    fibreCover += roots[x]*roots[a];
    if (roots[x]*roots[a]!==roots[x]+roots[a]+roots[b]-2) throw Error("even-X fibre");
    if (size<=256) for(let y=0;y<size;++y) {
      const yy=square(y);
      if((yy^mul(x3,y))===x) ++directOriginal;
      if((yy^y)===a) ++directFirst;
      if((yy^y)===b) ++directSecond;
    }
  }
  if(original!==artinSchreier || artinSchreier!==fibreCover || first!==second ||
     original!==first+second-size-1) throw Error("even-X quotient point counts");
  if(size<=256 && (original!==directOriginal || first!==directFirst || second!==directSecond))
    throw Error("even-X direct enumeration");
  return {degree,fieldSize:size,primitivePolynomial:modulus,primitiveCubeRoot:d,
    originalCurve:original,artinSchreierModel:artinSchreier,ellipticQuotients:[first,second],
    directDoubleLoop:size<=256};
}
function runEvenX() {
  const results=[];
  let s0=2,s1=0;
  for(let k=1;k<=8;++k) {
    const r=countEvenX(2*k);
    if(r.ellipticQuotients[0]!==r.fieldSize+1-s1 || r.originalCurve!==r.fieldSize+1-2*s1)
      throw Error("even-X Frobenius recurrence");
    results.push({...r,ellipticFrobeniusPowerSum:s1});
    [s0,s1]=[s1,-4*s0];
  }
  return results;
}

console.log(JSON.stringify(runEvenX(), null, 2));
