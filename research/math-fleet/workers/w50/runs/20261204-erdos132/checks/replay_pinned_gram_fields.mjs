// Independent finite-field replay of the three polynomial reconstruction identities.
function determinant(a, b, c, d, e, f, g, h, i) {
  return a * (e*i - f*h) - b * (d*i - f*g) + c * (d*h - e*g);
}

function check(prime) {
  const mod = n => ((n % prime) + prime) % prime;
  let triples = 0;
  let common = 0;
  let nondegenerate = 0;
  const vectors = [];
  for (let x = 0; x < prime; x++) {
    for (let y = 0; y < prime; y++) vectors.push([x, y]);
  }
  for (const [x, y] of vectors) for (const [u, v] of vectors) for (const [w, z] of vectors) {
    triples++;
    const [a,b,c,d,e,f,g,h,i] = [x*x,x*y,y*y, u*u,u*v,v*v, w*w,w*z,z*z];
    const product = mod((x*v-y*u) * (x*z-y*w) * (u*z-v*w));
    if (mod(determinant(a,b,c,d,e,f,g,h,i)) !== product) throw Error("Veronese determinant");
    const numerators = [
      determinant(1,b,c,1,e,f,1,h,i),
      determinant(a,1,c,d,1,f,g,1,i),
      determinant(a,b,1,d,e,1,g,h,1)
    ];
    for (let P=0; P<prime; P++) for (let Q=0; Q<prime; Q++) for (let R=0; R<prime; R++) {
      const value = mod(P*a+Q*b+R*c);
      if (value !== mod(P*d+Q*e+R*f) || value !== mod(P*g+Q*h+R*i)) continue;
      common++;
      if (product !== 0 && value !== 0) nondegenerate++;
      if (mod(product*P-value*numerators[0]) || mod(product*Q-value*numerators[1]) ||
          mod(product*R-value*numerators[2])) throw Error("Cramer coefficient");
    }
  }
  return {field: prime, triples, forms_per_triple: prime**3, common, nondegenerate};
}

console.log(JSON.stringify([2,3,5,7].map(check), null, 2));
