// Finite checks for the fixed-total local-solubility criterion at target 8782.
const target = 8782;
const mod = (value, m) => (value % m + m) % m;
const pyramid = e => e*(e+1)*(2*e+1)/6;
function valuation(value,p) {
  if (!value) return Infinity;
  let result=0;
  while (value%p===0) { value/=p; ++result; }
  return result;
}

function oddPrimeTable(p, precision, ePeriod, assertedPeriod, expected) {
  const modulus = p**precision;
  const groups = {simple:0, derivativeValuationOne:0, impossible:0};
  const allowed = [], witnesses = [];
  for (let e=0; e<ePeriod; ++e) {
    const s=mod(2*e+1,modulus), c=mod(pyramid(e)-target,modulus);
    let best=Infinity, root=null, numberOfRoots=0;
    for (let j=0; j<modulus; ++j) for (let k=0; k<modulus; ++k) {
      const l=mod(s-j-k,modulus);
      if (mod(j*k*l,modulus)!==c) continue;
      ++numberOfRoots;
      const v=Math.min(valuation(k*(l-j),p),valuation(j*(l-k),p));
      if (v<best) { best=v; root=[j,k,l]; }
    }
    const yes=numberOfRoots>0;
    if (yes !== expected.includes(e%assertedPeriod)) throw Error('incorrect residue table at '+e);
    if (!yes) { ++groups.impossible; continue; }
    if (!(precision>2*best)) throw Error('no certified lift at '+e);
    ++groups[best===0?'simple':'derivativeValuationOne'];
    allowed.push(e);
    witnesses.push({e,s,c,triple:root,derivativeValuation:best});
  }
  return {prime:p,modulus,ePeriod,assertedPeriod,allowedClasses:expected,groups,witnesses};
}

function checkTwoPowers(modulus) {
  const values=Array.from({length:modulus},()=>new Uint8Array(modulus));
  for(let j=0;j<modulus;j++) for(let k=j;k<modulus;k++) for(let l=k;l<modulus;l++) {
    values[(j+k+l)%modulus][j*k*l%modulus]=1;
  }
  let comparisons=0;
  for(let s=1;s<modulus;s+=2) for(let c=0;c<modulus;c++) {
    const d=mod(s**3-27*c,modulus);
    const predicted=c%2===0 ? c%4===0 : d===0 || valuation(d,2)%2===0;
    if(predicted!==(values[s][c]===1)) throw Error('incorrect dyadic criterion');
    ++comparisons;
  }
  return {modulus,comparisons};
}
const result={
  target,
  dyadicControls:[4,8,16,32,64,128,256].map(checkTwoPowers),
  tables:[
    oddPrimeTable(3,3,81,27,[0,1,2,5,6,9,10,11,13,14,15,16,18,19,20,23,24]),
    oddPrimeTable(5,1,5,5,[0,2,3]),
    oddPrimeTable(7,1,7,7,[0,1,2,4,5,6])
  ]
};
console.log(JSON.stringify(result,null,2));
