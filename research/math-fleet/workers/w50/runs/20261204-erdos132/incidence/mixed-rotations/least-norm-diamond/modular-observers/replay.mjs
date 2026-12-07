// Run with stock Node.js. Integer products are below 2^53.
const p = 370021;
const order = 420;
const generator = 249713;
for (let d = 2; d * d <= p; d++) if (p % d === 0) throw Error("modulus composite");
const powers = [1];
for (let k = 1; k <= order; k++) powers.push((powers[k - 1] * generator) % p);
if (powers[420] !== 1 || [2,3,5,7].some(q => powers[420/q] === 1)) throw Error("wrong order");
const subtract = (x, y) => (x + p - y) % p;
const omegaGap = subtract(powers[140], powers[280]);
const cosine = Array.from({length: order}, (_, k) => (powers[k] + powers[order-k]) % p);
const sine = Array.from({length: order}, (_, k) => omegaGap * subtract(powers[k], powers[order-k]) % p);
const images = new Set(sine);
let pairs = 0, permitted = 0, residueHits = 0, exceptional = 0;
for (let a = 0; a < order; a++) for (let b = 0; b < order; b++) {
  pairs++;
  const allowed = (a+b)%140 === 0 || a%140 === b%140;
  if (allowed) permitted++;
  if (!images.has(subtract(cosine[b], cosine[a]))) continue;
  residueHits++;
  if (!allowed) exceptional++;
}
if (exceptional !== 0) throw Error("unexpected off-axis zero");
console.log(JSON.stringify({prime:p, generator, order, pairs, permitted, residueHits, exceptional, distinctSineValues:images.size},null,2));
