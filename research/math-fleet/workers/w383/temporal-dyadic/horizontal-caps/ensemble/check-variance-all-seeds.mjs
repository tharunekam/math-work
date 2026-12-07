// Enumerate every finite choice of the left 2N-1 initial bits.
// The origin is black; all sites to its right, and all other seed sites, are white.
function census(N) {
  if (N < 1 || N > 10) throw Error('the direct checker uses a 30-bit physical window');
  const origin = 2 * N - 1;
  const seeds = 2 ** origin;
  const mask = 2 ** (3 * N) - 1;
  const tails = Array.from({length:N}, (_,t) => Array(t+2).fill(0));
  const whiteHistogram = Array(N).fill(0);
  let total = 0, squares=0;
  let endpointSum = 0;
  for (let seed = 0; seed < seeds; seed++) {
    let row = seeds + seed;
    let white = 0, weight = 0;
    const bit = i => (row >>> (origin+i)) & 1;
    for (let t = 0; t < N; t++) {
      white += 1 - bit(0);
      for (let h = 1; h <= t + 1; h++) {
        let core = true;
        for (let i = -h; i <= h-2; i++) if (!bit(i)) { core = false; break; }
        if (!core || !(bit(h-1) || bit(h))) break;
        tails[t][h]++;
        weight++;
      }
      row = ((row << 1) ^ (row | (row >>> 1))) & mask;
    }
    let d = 0;
    while (d <= N && !bit(-d) && !bit(d)) d++;
    if (d > N || weight !== white + d) throw Error('endpoint identity mismatch');
    whiteHistogram[white]++;
    total += weight; squares+=weight*weight;
    endpointSum += d;
  }
  for (let t=0;t<N;t++) for(let h=1;h<=t+1;h++) {
    const prob = t === 0 ? 1/2 : h < t ? 1.5 / 4**h : h === t ? 2 / 4**t : .5 / 4**t;
    if (tails[t][h] !== seeds*prob) throw Error('cap law mismatch');
  }
  let binomial = 1;
  for (let w=0;w<N;w++) {
    if (whiteHistogram[w] !== 2**N * binomial) throw Error('center trace law mismatch');
    binomial = binomial*(N-1-w)/(w+1);
  }
  if (3*total !== (3*N+1)*4**(N-1)-1) throw Error('sum mismatch');
  if (3*endpointSum !== 2*seeds*(1-4**(-N))) throw Error('distance mismatch');
  return {N,seeds,sum:total,sumOfSquares:squares,variance:squares/seeds-(total/seeds)**2};
}
console.log(JSON.stringify(Array.from({length:10},(_,i)=>census(i+1)),null,2));
