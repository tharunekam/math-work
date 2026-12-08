'use strict';

const { fourSeedPencil } = require('./four-seed-pencil.js');
const model = require('./cover-4.json').terminal[1];

// The progression is invariant under inversion of all five phases.
const reflect = [0,2,1,4,3], pins = [0,1,2,3,4];
function calibrationInventory() {
  const classes = new Map();
  for (let i = 0; i < 5; i++) for (let h = 0; h < 4; h++) {
    const other = pins.filter(p => p !== i);
    for (let b = 4; b < 8; b++) for (let a = 0; a < b; a++) {
      function descriptor(perm) {
        if (a < 4) {
          const pair = [[perm[i],h],[perm[other[b-4]],a]].sort((x,y) => x[0]-y[0]);
          return ['old',...pair.flat()].join(',');
        }
        const bisector = [perm[other[a-4]],perm[other[b-4]]].sort((x,y) => x-y);
        return ['axis',perm[i],h,...bisector].join(',');
      }
      const key = [descriptor(pins),descriptor(reflect)].sort()[0];
      if (!classes.has(key)) classes.set(key,{ key, chart:4*i+h, merge:[a,b], descriptions:[] });
      classes.get(key).descriptions.push([4*i+h,a,b]);
    }
  }
  return Array.from(classes.values());
}
module.exports={ calibrationInventory };
if (require.main === module) {
  for (const entry of calibrationInventory()) {
    const B = fourSeedPencil(model,entry.chart,false,entry.merge);
    const encode = p => B.K.rect(p).map(row => row.map(String));
    const common = B.build(0).guards.slice(0,1+B.n+B.n*(B.n-1)/2);
    console.log(JSON.stringify({ ...entry, forced:encode(B.forced), guards:common.map(encode) }));
  }
}
