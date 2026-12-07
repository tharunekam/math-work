/**
 * Exhaust the signed total s = 2(a+b+c)+3 for P(a)+P(b)+P(c)=target.
 *
 * The factors a+b+1, b+c+1, c+a+1 sum to s and have product
 * (s³-s-24·target)/24. Enumerating the smallest factor leaves a quadratic.
 * The bound controls only the sum. Individual indices are unrestricted.
 */
function cubicRoots(prime, constant) {
  const mod = value => (value % prime + prime) % prime;
  constant = mod(constant);
  function trim(coefs) {
    while (coefs.length && coefs.at(-1) === 0) coefs.pop();
    return coefs;
  }
  function scalarPower(base, exponent) {
    let product = 1;
    while (exponent > 0) {
      if (exponent % 2) product = product * base % prime;
      base = base * base % prime;
      exponent = Math.floor(exponent / 2);
    }
    return product;
  }
  function remainder(poly, divisor) {
    const result = trim([...poly]);
    const inverse = scalarPower(divisor.at(-1), prime - 2);
    while (result.length >= divisor.length) {
      const offset = result.length - divisor.length;
      const quotient = result.at(-1) * inverse % prime;
      for (let i = 0; i < divisor.length; ++i) {
        result[offset+i] = mod(result[offset+i] - quotient * divisor[i]);
      }
      trim(result);
    }
    return result;
  }
  function monicGcd(a, b) {
    while (b.length) [a,b] = [b,remainder(a,b)];
    const inverse = scalarPower(a.at(-1), prime - 2);
    return a.map(x => x * inverse % prime);
  }
  function divideMonicExactly(dividend, divisor) {
    const work = [...dividend], quotient = [];
    for (let i = work.length - divisor.length; i >= 0; --i) {
      quotient[i] = work[i+divisor.length-1];
      for (let j = 0; j < divisor.length; ++j) {
        work[i+j] = mod(work[i+j] - quotient[i] * divisor[j]);
      }
    }
    if (work.some(x => x !== 0)) throw Error('inexact polynomial division');
    return trim(quotient);
  }
  function multiply(a, b, modulus) {
    const product = Array(Math.max(0,a.length+b.length-1)).fill(0);
    for (let i = 0; i < a.length; ++i) {
      for (let j = 0; j < b.length; ++j) {
        product[i+j] = (product[i+j] + a[i] * b[j]) % prime;
      }
    }
    return remainder(product,modulus);
  }
  function power(base, exponent, modulus) {
    let product = [1];
    while (exponent > 0) {
      if (exponent % 2) product = multiply(product,base,modulus);
      base = multiply(base,base,modulus);
      exponent = Math.floor(exponent / 2);
    }
    return product;
  }
  function subtractMonomial(poly, degree) {
    const result = [...poly];
    while (result.length <= degree) result.push(0);
    result[degree] = mod(result[degree] - 1);
    return trim(result);
  }
  function isRoot(x) {
    return mod((x*x % prime) * x - x - constant) === 0;
  }
  if (prime < 151) {
    return Array.from({length:prime},(_,x) => x).filter(isRoot);
  }
  const cubic = [mod(-constant), prime-1, 0, 1];
  // gcd(X^p-X, cubic) is the product of its distinct linear factors.
  const linearFactors = monicGcd(cubic,subtractMonomial(power([0,1],prime,cubic),1));
  const roots = [];
  function split(poly) {
    if (poly.length < 2) return;
    if (poly.length === 2) {
      roots.push(mod(-poly[0]));
      return;
    }
    for (let shift = 0; shift < prime; ++shift) {
      const test = subtractMonomial(power([shift,1],(prime-1)/2,poly),0);
      const factor = monicGcd(poly,test);
      if (factor.length > 1 && factor.length < poly.length) {
        split(factor);
        split(divideMonicExactly(poly,factor));
        return;
      }
    }
    throw Error('linear factors could not be separated');
  }
  split(linearFactors);
  if (new Set(roots).size !== linearFactors.length-1 || !roots.every(isRoot)) {
    throw Error('incomplete or incorrect field roots');
  }
  return roots;
}

const absolute = x => x < 0n ? -x : x;

function floorCubeRoot(value) {
  let root = Math.floor(Math.cbrt(Number(value)));
  while (BigInt(root+1)**3n <= value) ++root;
  while (BigInt(root)**3n > value) --root;
  return root;
}

function floorSquareRoot(value) {
  let root = BigInt(Math.floor(Math.sqrt(Number(value))));
  while ((root+1n)**2n <= value) ++root;
  while (root*root > value) --root;
  return root;
}

function audit(target, bound, lower, useSignBound=false) {
  // The bounds keep every sieve coefficient exactly representable in Number,
  // and segment storage uses arbitrary-precision integers.
  if (!Number.isSafeInteger(target) || Math.abs(target) > 10_000_000 ||
      !Number.isSafeInteger(bound) || bound < 1 || bound > 105_000_001 || bound%2 !== 1) {
    throw Error('expected an odd bound between 1 and 105000001');
  }
  const n = BigInt(target);
  const productAt = s => (s*s*s-s-24n*n)/24n;
  const maxProduct = [BigInt(bound),-BigInt(bound)]
    .map(s => absolute(productAt(s))).reduce((a,b) => a>b?a:b);
  // A normalized triple has two factors of sign opposite to s. Their ordered
  // magnitudes d <= b satisfy d*b*(|s|+d+b) = |C|.
  let alpha = 0.18;
  for (let k=0; k<8; ++k) alpha -= (alpha*alpha*(1+2*alpha)-1/24)/(2*alpha+6*alpha*alpha);
  function smallFactorLimit(total, product) {
    let d=Math.floor(alpha*Number(total));
    const value=k => BigInt(k)**2n*(total+2n*BigInt(k));
    while(value(d+1)<=product) ++d;
    while(value(d)>product) --d;
    return d;
  }
  const least = BigInt(lower+2);
  const normalized = useSignBound && lower>0 && least**3n>9n*least+216n*absolute(n);
  let maxSmallDivisor = floorCubeRoot(maxProduct);
  if(normalized) {
    const candidate=smallFactorLimit(BigInt(bound),maxProduct);
    const next=BigInt(candidate+1);
    // For fixed d, (t³-t+24|n|)/24-d²(t+2d) is convex on [0,bound].
    if(2n*next**3n<=absolute(n) ||
        24n*next**2n*(BigInt(bound)+2n*next)<=BigInt(bound)**3n-BigInt(bound)+24n*absolute(n)) {
      throw Error('global small-factor bound was not established');
    }
    maxSmallDivisor=candidate;
  }
  const composite = new Uint8Array(maxSmallDivisor+1), progressions = [];
  let primes = 0, rootClasses = 0;
  for (let p = 2; p <= maxSmallDivisor; ++p) {
    if (composite[p]) continue;
    ++primes;
    for (let k = p*p; k <= maxSmallDivisor; k += p) composite[k] = 1;
    const period = p <= 3 ? 6*p : p;
    const classes = [];
    if (p <= 3) {
      // e=(s-1)/2. P(e) is periodic modulo p with period 6p.
      for (let e = 0; e < period; ++e) {
        if ((e*(e+1)*(2*e+1)/6-target)%p === 0) classes.push(e);
      }
    } else {
      for (const root of cubicRoots(p,24*target)) {
        const delta = root-1;
        classes.push((((delta % 2 === 0 ? delta : delta+p)/2)+p)%p);
      }
    }
    rootClasses += classes.length;
    if (classes.length) progressions.push({p,period,classes});
  }
  const squares64 = new Uint8Array(64);
  for (let i = 0; i < 64; ++i) squares64[i*i%64] = 1;
  const solutions = new Set(), first = (-bound-1)/2, last = (bound-1)/2;
  let primeDivisions = 0, smallPositiveDivisors = 0, squareDiscriminants = 0;
  const zeroProductTotals = [];
  let oddTotals = 0;
  const cuts = lower ? [[first,(-lower-3)/2],[(lower+1)/2,last]] : [[first,last]];
  for (const [left,right] of cuts) for (let start = left; start <= right; start += 32768) {
    const length = Math.min(32768,right-start+1);
    oddTotals += length;
    const remaining = new Array(length), products = new Array(length);
    const factors = Array.from({length},() => []);
    for (let i = 0; i < length; ++i) {
      const product = productAt(BigInt(2*(start+i)+1));
      products[i] = product;
      remaining[i] = absolute(product);
      if (products[i] !== product || remaining[i] !== absolute(product)) {
        throw Error('segmented integer range exceeded');
      }
    }
    for (const {p,period,classes} of progressions) {
      const prime = BigInt(p);
      for (const residue of classes) {
        for (let i = ((residue-start)%period+period)%period; i < length; i += period) {
          let value = remaining[i];
          if (!value) continue;
          if (value%prime !== 0n) throw Error('incorrect root progression');
          let exponent = 0;
          do {
            value /= prime;
            ++exponent;
          } while (value%prime === 0n);
          remaining[i] = value;
          primeDivisions += exponent;
          factors[i].push([p,exponent]);
        }
      }
    }
    for (let i = 0; i < length; ++i) {
      const product = products[i], total = BigInt(2*(start+i)+1);
      if (!product) {
        // Taking factors (0,0,total) already produces one representation.
        zeroProductTotals.push(Number(total));
        continue;
      }
      const limit = normalized ? smallFactorLimit(absolute(total),absolute(product)) : floorCubeRoot(absolute(product));
      if (remaining[i] !== 1n && remaining[i] <= BigInt(limit)) {
        throw Error('unrecorded small factor');
      }
      const divisors = [1];
      for (const [p,exponent] of factors[i]) {
        const initial = divisors.length;
        for (let j = 0; j < initial; ++j) {
          let d = divisors[j];
          for (let k = 0; k < exponent && d*p <= limit; ++k) {
            d *= p;
            divisors.push(d);
          }
        }
      }
      smallPositiveDivisors += divisors.length;
      for (const divisor of divisors) {
        const d = BigInt(divisor), cofactor = product/d;
        for (const sign of (normalized ? [total<0n?1n:-1n] : [1n,-1n])) {
          const x = sign*d, sum = total-x, disc = sum*sum-4n*sign*cofactor;
          if (disc < 0n || !squares64[Number(disc&63n)]) continue;
          const root = floorSquareRoot(disc);
          if (root*root !== disc || (sum+root)%2n) continue;
          ++squareDiscriminants;
          const y = (sum+root)/2n, z = sum-y;
          if (absolute(y) < d || absolute(z) < d) continue;
          const abc = [x,y,z].map(j => (total-2n*j-1n)/2n)
            .sort((a,b) => a<b?-1:a>b?1:0);
          if (abc.reduce((v,a) => v+a*(a+1n)*(2n*a+1n)/6n,0n) !== n) {
            throw Error('candidate failed original equation');
          }
          solutions.add(abc.join(','));
        }
      }
    }
  }
  return {target, bound, lower, normalized, oddTotals, maxSmallDivisor, primes,
    rootClasses, primeDivisions, smallPositiveDivisors, discriminants:(normalized?1:2)*smallPositiveDivisors,
    squareDiscriminants, zeroProductTotals, solutions:[...solutions].sort()};
}

const expect = (ok, message) => { if (!ok) throw Error(message); };
for (const [p,expected] of [[97,[58,68]],[227,[59,109]],[13618069,[632304,13301917]]]) {
  expect(cubicRoots(p,210768).sort((a,b)=>a-b).join()===expected.join(),'ramified cubic root regression');
}
const small = audit(8782,32767,0);
expect(small.smallPositiveDivisors===161593 && small.solutions.length===0,'direct-enumeration control');
const positive = audit(15,31,0);
expect(positive.solutions.length===6 && positive.solutions.includes('0,1,3'),'positive original-equation control');
const bands = [[0,5000001,false],[5000001,15000001,false],[15000001,35000001,false],
  [35000001,65000001,false],[65000001,105000001,true]];
const totals = {oddTotals:0,smallPositiveDivisors:0,discriminants:0,squareDiscriminants:0};
for (const [lo,hi,useSignBound] of bands) {
  const result = audit(8782,hi,lo,useSignBound);
  console.log(JSON.stringify(result));
  expect(result.solutions.length===0 && result.zeroProductTotals.length===0,'original integer witness found');
  for (const name of Object.keys(totals)) totals[name] += result[name];
}
console.log(JSON.stringify(totals));
