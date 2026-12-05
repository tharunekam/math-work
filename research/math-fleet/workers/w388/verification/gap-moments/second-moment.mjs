function check(assertion, message) {
  if (!assertion) throw new Error(message)
}
function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b]
  return a
}
function stats(gaps) {
  let sum = 0
  let squares = 0
  let adjacent = 0
  let max = 0
  const m = gaps.length
  for (let i = 0; i < m; i++) {
    const u = gaps[i]
    sum += u
    squares += u * u
    adjacent += u * gaps[(i + 1) % m]
    max = Math.max(max, u)
  }
  return {count:m, period:sum, squares, adjacent, max}
}
function originalGaps(P) {
  const gaps = []
  let previous = 1
  for (let n = 2; n <= P + 1; n++) {
    if (gcd(n, P) === 1) {
      gaps.push(n - previous)
      previous = n
    }
  }
  return Uint32Array.from(gaps)
}
function compareLift(P, q, gaps, keep) {
  check(gcd(P, q) === 1, "q must be new")
  const old = stats(gaps)
  check(old.period === P, "old period")
  const m = gaps.length
  const next = keep ? new Uint32Array(m * (q - 1)) : null
  let location = 1
  let span = 0
  let newSquares = 0
  let count = 0
  let max = 0
  for (let period = 0; period < q; period++) {
    for (let j = 0; j < m; j++) {
      const delta = gaps[j]
      span += delta
      location += delta
      if (location % q !== 0) {
        newSquares += span * span
        if (next !== null) next[count] = span
        count++
        max = Math.max(max, span)
        span = 0
      }
    }
  }
  check(location === 1 + q * P && span === 0 && count === (q-1)*m, "new period")
  let extra = 0
  let exceptionalPairs = 0
  for (let i = 0; i < m; i++) {
    let t = 2
    while (gaps[(i + t - 1) % m] % q === 0) {
      check(t <= m, "a full period of divisible gaps is impossible")
      extra += 2 * gaps[i] * gaps[(i + t) % m]
      exceptionalPairs++
      t++
    }
  }
  check(newSquares === q*old.squares + 2*old.adjacent + extra, "second moment expansion")
  const lhs = BigInt(m) * BigInt(newSquares)
  const rhs = BigInt((q-2)*m) * BigInt(old.squares) + 4n*BigInt(P)**2n
  check(lhs >= rhs, "normalized recurrence")
  return {next, receipt:{P,q,m,oldSquares:old.squares,neighborProducts:old.adjacent,
    newSquares,extra,exceptionalPairs,count,max,normalizedNumerator:String(BigInt(count)*BigInt(newSquares)),
    normalizedDenominator:String((BigInt(P)*BigInt(q))**2n),recurrenceSlack:String(lhs-rhs)}}
}
function main() {
  const primes = [2,3,5,7,11,13,17,19,23]
  let P = 1
  let gaps = new Uint32Array([1])
  const primorial = []
  for (const q of primes) {
    const {next, receipt} = compareLift(P,q,gaps,q !== 23)
    primorial.push(receipt)
    P *= q
    gaps = next
  }
  const small = []
  for (let mask = 0; mask < 64; mask++) {
    let period = 1
    for (let i=0; i<6; i++) if ((mask >> i) & 1) period *= primes[i]
    const base = originalGaps(period)
    for (const q of primes) if (period % q !== 0) small.push(compareLift(period,q,base,false).receipt)
  }
  return {primorial, testedArbitraryLifts:small.length, arbitraryWithStrictCorrection:small.filter(x=>x.extra>0).length,
    example:small.find(x=>x.P===70 && x.q===3)}
}

console.log(JSON.stringify(main(), null, 2))
