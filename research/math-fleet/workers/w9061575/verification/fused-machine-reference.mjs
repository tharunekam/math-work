// Signed Legendre stack, independent executable specification of the Lean transport.
const accumulatorModulus = 1n << 32n;
const stackRadix = 1n << 42n;
const argumentRadix = 1n << 29n;
const cutoffRadix = 2048n;
const smallLimit = 200000;

const least = new Uint32Array(smallLimit + 1);
const primeCounts = new Uint32Array(smallLimit + 1);
const primes = [];
for (let n = 2; n <= smallLimit; n++) {
  if (least[n] === 0) {
    least[n] = n;
    primes.push(n);
  }
  for (const p of primes) {
    if (p > least[n] || p * n > smallLimit) break;
    least[p * n] = p;
  }
  primeCounts[n] = primes.length;
}
const wheel = [0];
for (let n = 1; n <= 2310; n++) {
  wheel[n] = wheel[n - 1] + Number([2, 3, 5, 7, 11].every(p => n % p !== 0));
}

export function cutoff(index) {
  return primes[index + 4];
}

export function terminalValue(x, index) {
  if (index === 0) return Math.floor(x / 2310) * 480 + wheel[x % 2310];
  if (x === 0) return 0;
  const p = cutoff(index);
  if (x <= p) return 1;
  if (x < smallLimit && x <= p * p) return primeCounts[x] + 1 - (index + 5);
  return undefined;
}

function encode(index, argument, sign) {
  return 1n + BigInt(argument) + argumentRadix * (BigInt(index) + cutoffRadix * BigInt(sign));
}

function update(accumulator, sign, value) {
  const unsigned = BigInt(value) % accumulatorModulus;
  return (accumulator + (sign ? accumulatorModulus - unsigned : unsigned)) % accumulatorModulus;
}

export function executeMachine(x, a, lookup, limit = Infinity) {
  let word = accumulatorModulus * encode(a, x, 0);
  let steps = 0;
  let maxBits = 0;
  while (word >= accumulatorModulus && steps < limit) {
    const accumulator = word % accumulatorModulus;
    const stack = word / accumulatorModulus;
    const tail = stack / stackRadix;
    const field = (stack % stackRadix) - 1n;
    const n = Number(field % argumentRadix);
    const higher = field / argumentRadix;
    const index = Number(higher % cutoffRadix);
    const sign = Number(higher / cutoffRadix);
    const direct = lookup(n, index);
    if (direct !== undefined) {
      word = update(accumulator, sign, direct) + accumulatorModulus * tail;
    } else {
      const child = Math.floor(n / cutoff(index));
      const previous = index - 1;
      if (index === 1) {
        const value = terminalValue(n, 0) - terminalValue(child, 0);
        word = update(accumulator, sign, value) + accumulatorModulus * tail;
      } else {
        const leftStack = encode(previous, n, sign) + stackRadix * tail;
        const rightValue = lookup(child, previous);
        if (rightValue === undefined) {
          const next = encode(previous, child, 1 - sign) + stackRadix * leftStack;
          word = accumulator + accumulatorModulus * next;
        } else {
          word = update(accumulator, 1 - sign, rightValue) + accumulatorModulus * leftStack;
        }
      }
    }
    steps++;
    if (steps % 16 === 0) maxBits = Math.max(maxBits, word.toString(2).length);
  }
  return {steps, word: word.toString(), maxBits};
}

export function machineReference(x, a, limit = Infinity) {
  return executeMachine(x, a, terminalValue, limit);
}
