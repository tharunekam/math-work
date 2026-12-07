'use strict';
const sizes = [4,5,6,8,10,12,16,20,32,48,64,96,128];
const receipt = sizes.map(centres => {
  const positiveNumbers = new Set();
  const predicted = new Set();
  let unitPairs = 0;
  for (let i = 0; i < centres; i++) {
    for (let j = i+1; j < centres; j++) {
      if (i > 0) predicted.add(i*j);
      for (let k = 0; k < centres; k++) {
        const excess = (k-i)*(k-j);
        if (excess === 0) unitPairs++;
        if (excess > 0) positiveNumbers.add(excess);
      }
    }
  }
  if (unitPairs !== centres*(centres-1) || predicted.size !== positiveNumbers.size ||
      [...positiveNumbers].some(value => !predicted.has(value))) throw new Error('Exact profile mismatch');
  return {centres,sites:centres*(centres+1)/2,unitPairs,rank:1+predicted.size,excess:centres*(centres-1)/2};
});
console.log(JSON.stringify(receipt,null,2));
