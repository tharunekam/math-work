function audit() {
  const index = [1,3,4,6,7,9,12,13,15,17,19,21,23,25,27,29];
  const seeds = [1,1,1,1,1,1,9,9,9,81,9,183,9,183,199,199];
  const step = (x, w) => (x ^ ((x << 1) | (x << 2))) & (2 ** w - 1);
  let anchor = 0;
  for (let word = 1; word < 4096; word += 2) {
    let x = word;
    for (let t = 0; t < 64; t++) x = step(x, 12);
    if (x !== word) throw Error("Twelve-bit return failed for " + word);
    anchor++;
  }
  const cases = index.map((j,n) => {
    const w = j+1, stride = Math.min(256,2**n), count = 2**n/stride;
    const points = [seeds[n]];
    // A second, sitewise evaluator has no shifts in the physical update.
    let interior = Array.from({length:w}, (_,i) => Math.floor(seeds[n] / 2**i) % 2);
    let x = seeds[n];
    for (let b = 0; b < count; b++) {
      for (let t = 0; t < stride; t++) {
        x = step(x,w);
        interior = interior.map((v,i) => v ^ ((interior[i-1]||0) | (interior[i-2]||0)));
      }
      const independent = interior.reduce((total, bit, i) => total + bit * 2**i, 0);
      if (independent !== x) throw Error("Physical checkpoint mismatch");
      points.push(x);
    }
    const changed = x ^ seeds[n];
    if (changed !== 2**j) throw Error("The indicated site was not the first mismatch");
    return {n, width:w, first_difference:j, stride, points};
  });
  return {anchor_width:12, anchor_ticks:64, normalized_states:anchor,
          anchor_updates:anchor*64, witness_updates:cases.reduce((a,c)=>a+2**c.n,0), cases};
}
console.log(JSON.stringify(audit(),null,2));
