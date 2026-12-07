/* Compute maximal common-prime windows using signed integer Fibonacci carries. */
function solveWindows(count) {
  if (count !== 2 && count !== 3) throw new Error("Choose two or three primes");
  const width = count === 2 ? 18 : 47;
  const threshold = Math.floor((5 * (width - 1) + 2) / 2) + 1;
  const bias = 3 * threshold + 15;
  const axis = 2 * bias + 1;
  const moves = new Map();

  function pack(u, v, linear, square) {
    if (Math.abs(u) > bias || Math.abs(v) > bias) throw new Error("Storage capacity exceeded");
    return (((u + bias) * axis + v + bias) * 3 + linear) * 25 + square;
  }
  function unpack(code) {
    const square = code % 25;
    const rest = Math.floor(code / 25);
    const linear = rest % 3;
    const coords = Math.floor(rest / 3);
    return [Math.floor(coords / axis) - bias, coords % axis - bias, linear, square];
  }
  function step(code, phase, digit) {
    const index = (12 * code + phase) * 2 + digit;
    if (moves.has(index)) return moves.get(index);
    const [u, v, linear, square] = unpack(code);
    const linearOptions = linear ? [[linear, 0]] : [[0, 0], [phase % 3 ? 2 : 1, 5]];
    let squareOptions;
    if (!square) {
      squareOptions = [[0, 0]];
      if (phase % 2) squareOptions.push([1 + (phase - 1) / 2, 1]);
    } else if (square <= 12) {
      squareOptions = [[square + 6, square <= 6 ? 0 : 1]];
    } else {
      squareOptions = [[square, 0]];
    }
    const out = [];
    for (const [l, linearWeight] of linearOptions) {
      for (const [s, squareWeight] of squareOptions) {
        const w = u + v + 5 * digit - linearWeight - squareWeight;
        if (Math.min(w, u) >= threshold || Math.max(w, u) <= -threshold) continue;
        out.push(pack(w, u, l, s));
      }
    }
    moves.set(index, out);
    return out;
  }

  const profiles = [new Map(), new Map()];
  function record(parity, mask, tag) {
    const tags = profiles[parity].get(mask) || new Set();
    tags.add(tag);
    profiles[parity].set(mask, tags);
  }
  const queue = [], visited = new Set();
  function enqueue(phase, parity, tag, live) {
    const codes = Array.from(live).sort((a,b) => a-b);
    const key = [phase, parity, tag, ...codes].join(",");
    if (visited.has(key)) return;
    visited.add(key);
    queue.push({phase, parity, tag, codes});
  }
  enqueue(0, 0, 0, [pack(0, 0, 0, 0)]);
  let peak = 0;
  for (let row = 0; row < queue.length; row++) {
    const {phase, parity, tag, codes} = queue[row];
    peak = Math.max(peak, codes.length);
    if (phase === 1) {
      let mask = 0n;
      for (const code of codes) {
        const [u, v, linear, square] = unpack(code);
        const k = square - 13;
        if (k < 0 || !linear || (linear === 1 && k % 3 === 0)) continue;
        const offset = -(u + v + (k % 2 ? -2 : 2)) / 5;
        if (Number.isInteger(offset) && offset >= 0 && offset < width) mask |= 1n << BigInt(offset);
      }
      record(parity, mask, [0,1,2,3,3,4,5,5,5][tag]);
    }
    for (const digit of [0,1]) {
      const live = new Set();
      for (const code of codes) for (const dest of step(code, phase, digit)) live.add(dest);
      enqueue((phase + 11) % 12, parity ^ (digit && phase % 3 !== 0 ? 1 : 0),
              Math.min(8, 2 * tag + digit), live);
    }
  }

  const fib = [0,1];
  while (fib.at(-1) <= width) fib.push(fib.at(-1) + fib.at(-2));
  const direct = new Set();
  for (let s=2; s<fib.length; s++) for (let t=2; t<fib.length; t++) {
    if (s%3 || t%3) direct.add(fib[s] + fib[t]**2);
  }
  for (let x=-width-1; x<0; x++) {
    let mask=0n;
    for (let j=0; j<width; j++) if (direct.has(x+j)) mask |= 1n << BigInt(j);
    record((x%2+2)%2, mask, x);
  }

  const answers = profiles.map((profile, parity) => {
    const entries = Array.from(profile);
    const floor = (count === 2 ? [17,16] : [46,45])[parity];
    const required = (1n << BigInt(floor)) - 1n;
    const winners = new Set();
    let best = -1;
    function expandTags(rows, pos, chosen) {
      if (pos === rows.length) {
        winners.add(chosen.slice().sort((a,b) => a-b).join(","));
        return;
      }
      for (const tag of entries[rows[pos]][1]) expandTags(rows, pos+1, [...chosen, tag]);
    }
    function search(start, chosen, union) {
      if (chosen.length === count-1) {
        const missing = required & ~union;
        for (let k=start; k<entries.length; k++) {
          const tail = entries[k][0];
          if ((tail & missing) !== missing) continue;
          const mask = union | tail;
          let run = floor;
          while ((mask >> BigInt(run)) & 1n) run++;
          if (run > best) { best = run; winners.clear(); }
          if (run === best) expandTags([...chosen,k], 0, []);
        }
      } else {
        for (let k=start; k<entries.length; k++) search(k, [...chosen,k], union | entries[k][0]);
      }
    }
    search(0, [], 0n);
    if (best !== floor) throw new Error("Sharp bound failed");
    const anchors = [...winners].sort().map(z => z.split(",").map(Number));
    for (const group of anchors) for (let j=0; j<best; j++) {
      if (!group.some(x => direct.has(x+j))) throw new Error("Missing lower-bound witness");
    }
    return {parity, masks: entries.length, maximum: best, extremal_anchors: anchors};
  });
  return {prime_count: count, width, absorbing_threshold: threshold, states: queue.length,
          edges: 2*queue.length, maximum_subset_size: peak, parities: answers};
}

const count = Number(process.argv[2]);
console.log(JSON.stringify(solveWindows(count), null, 2));
