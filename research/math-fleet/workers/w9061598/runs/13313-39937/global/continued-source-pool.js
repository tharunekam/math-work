"use strict";

const A = 13313n;
const B = 39937n;
const F = 1238926361552897n;
const P = 93461639715357977769163558199606896584051237541638188580280321n;
const X = 10321n;
const Y = 2n ** 3328n + 1n;
const NA = (A ** 64n + 1n) / 2n;
const NB = (B ** 64n + 1n) / 2n;
const C = Y / ((2n ** 256n + 1n) * A * B);

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a >= 0n ? a : -a;
}

function powerMod(a, e, modulus) {
  let result = 1n;
  for (a %= modulus; e !== 0n; e >>= 1n) {
    if (e % 2n !== 0n) result = result * a % modulus;
    a = a * a % modulus;
  }
  return result;
}

function dyadicResidue(base, index, modulus) {
  let residue = base % modulus;
  for (let i = 0; i < index; i++) residue = residue * residue % modulus;
  return residue;
}

function dyadicGcd(base, modulus) {
  const bitLength = modulus.toString(2).length;
  const residue = dyadicResidue(base, bitLength, modulus);
  return {bitLength, residue, gcd: gcd(modulus, residue + modulus - 1n)};
}

function primeByTrialDivision(p) {
  for (let divisor = 2n; divisor * divisor <= p; divisor++) {
    if (p % divisor === 0n) return p === divisor;
  }
  return p >= 2n;
}

function checkFixedRanks(pool) {
  const sources = {A64: NA, B64: NB, binary3328: Y, sixthMark: X};
  const bases = [{name: "F", value: F, first: 3}, {name: "P", value: P, first: 8},
    {name: "X", value: X, first: 9}];
  const universal = {};
  for (const {name, value} of bases) {
    universal[name] = {};
    for (const [source, modulus] of Object.entries(sources)) {
      const checked = dyadicGcd(value, modulus);
      if (checked.gcd !== 1n) throw Error("unexpected source gcd");
      universal[name][source] = checked;
    }
  }
  const banned = [[F,1,5n],[F,2,17n],[F,4,929n],[F,5,257n],
    [P,6,16001n],[P,7,769n]];
  const smallLayers = banned.map(([value,index,q]) => {
    const residue = dyadicResidue(value,index,q);
    if (residue !== q-1n || !primeByTrialDivision(q)) throw Error("bad fixed layer");
    return {value,index,q,residue};
  });
  const minusThree = [B,P,X].map(prime => {
    const exponent = (prime-1n)/8n;
    if ((prime-1n)%8n !== 0n) throw Error("missing factor 8");
    const residue = powerMod(prime-3n,exponent,prime);
    if (residue === 1n) throw Error("unfiltered repeated prime");
    return {prime,exponent,residue};
  });
  const product = pool.reduce((acc,p)=>acc*BigInt(p),1n);
  const poolChecks = bases.map(({name,value,first}) => {
    const primary = dyadicGcd(value,product);
    const exceptional=[];
    let index=first;
    for (;;index++) {
      const successor = (value**(1n<<BigInt(index))+3n)/4n;
      if (successor>product) break;
      if (product%successor===0n) throw Error("secondary support can fit in the pool");
      exceptional.push({index,gcd:gcd(product,successor)});
    }
    if (![1n,3n,5n,7n,15n,21n,35n,105n].includes(primary.gcd)) {
      throw Error("unexpected pooled primary source");
    }
    return {name,primary,exceptional,firstTooLarge:index};
  });
  const fixedPool = Object.fromEntries(Object.entries({NA,NB,C}).map(([k,n])=>[k,gcd(n,product)]));
  if (Object.values(fixedPool).some(g=>g!==1n)) throw Error("fixed support intersects finite pool");
  return {universal,smallLayers,minusThree,pool,poolBits:product.toString(2).length,fixedPool,poolChecks};
}

const pool=[3,5,7,19,31,223,607,3967,19423,20641,41281,79873,82561,82567,126943,131071,155383,165133,330271,524287,852031,1048573,1321063,3408127,4194271,6816253,10568671,13632511,16248703,17811901,33554167,35623801,109059967,109060087,169096063,218120191,549613891,1073733343,1352768503,2079833983,2147477503,2147483647,3489922783,3489923071,5091590143,5671551007,6979846141,12759711751,13959692281,17587644511,27919382527,27919384561,33097822063,35175289021,43285741567,55838764543,83753719801,105519261823,109070346367,140689062781,167505342457,281396987503,281401982431,408305664127,446710120447,670029758407,844154094583,893419249663,893420240893,893420305951,1451917058047,1633243104127,1688297376991,1786840481791,2177765568487,2251215838813,2770461986197,2903834115583,3266486208511,3573681225727,5672564979331,6354384055807,6753211670263,8473042448383,8796067856383,9004845889471,14294724902911,18677131378687,20765582454751,26274653712511];
console.log(JSON.stringify(checkFixedRanks(pool),(_,x)=>typeof x==="bigint"?String(x):x,2));
