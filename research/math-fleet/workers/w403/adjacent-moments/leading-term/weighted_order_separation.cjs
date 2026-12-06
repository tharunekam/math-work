'use strict';

const {sortedKeys, walkOddFactorials} = require('./separate_odd_factorials.cjs');

function findKey(keys, key) {
  let left = 0;
  let right = keys.length - 1;
  while (left < right) {
    const middle = Math.floor((left + right) / 2);
    if (keys[middle] < key) left = middle + 1;
    else right = middle;
  }
  if (keys[left] !== key) throw Error('Missing factorial key');
  return left;
}

function weightedSeparation(last, keys = sortedKeys(last), baseExponent = 27) {
  const end = keys.length - 1;
  const circular = 2n * keys[0] - keys[end];
  let smallest = circular;
  for (let i = 1; i <= end; ++i) {
    const gap = keys[i] - keys[i - 1];
    if (gap < smallest) smallest = gap;
  }
  const margin = smallest - 2n;
  if (margin <= 0n) throw Error('Overlapping enclosures');
  const ceiling = (1n << 62n) + 2n;
  const baseWeight = 1n << BigInt(baseExponent);
  const cutoff = Number((2n * ceiling + 2n * margin) / (margin * baseWeight));
  let checked = 0;
  let maximum = baseExponent;
  const exceptions = [];
  if (cutoff >= 3) walkOddFactorials(Math.min(last, cutoff), (order, key) => {
    const i = findKey(keys, key);
    const below = i === 0 ? circular : key - keys[i - 1];
    const above = i === end ? circular : keys[i + 1] - key;
    const localMargin = (below < above ? below : above) - 2n;
    let exponent = baseExponent;
    while (localMargin * (BigInt(order) * (1n << BigInt(exponent)) - 2n) <= 2n * ceiling) {
      ++exponent;
    }
    maximum = Math.max(maximum, exponent);
    if (exponent > baseExponent) exceptions.push({
      smaller_order: order, sufficient_exponent: exponent,
      key: String(key), gap_below: String(below), gap_above: String(above)
    });
    ++checked;
  });
  return {last_order:last, odd_factorials:keys.length, base_minimum_exponent:baseExponent,
    global_grid_margin:String(margin), last_order_requiring_individual_test:cutoff,
    individually_tested_odd_orders:checked, sufficient_exponent_for_all_pairs:maximum, exceptions};
}

function possiblePairs(weighted, keys) {
  const last=weighted.last_order, want=new Set();
  const specs=[];
  const ceil=(1n<<62n)+2n, M=1n<<BigInt(weighted.base_minimum_exponent);
  for(const item of weighted.exceptions){
    const p=BigInt(item.smaller_order), key=BigInt(item.key);
    const radius=(2n*ceil)/(p*M-2n)+2n;
    const candidates=[];
    // Some inputs may require a circular scan. Reject a neighborhood that reaches the join.
    if(key-radius<=keys[0]||key+radius>=keys[keys.length-1])throw Error('wrap');
    let l=0,h=keys.length-1;
    while(l<h){const m=Math.floor((l+h)/2);if(keys[m]<key-radius)l=m+1;else h=m}
    while(l<keys.length&&keys[l]<=key+radius){
      if(keys[l]!==key){candidates.push(keys[l]);want.add(keys[l])}l++;
    }
    specs.push({item,candidates});
  }
  const order=new Map();walkOddFactorials(last,(i,key)=>{if(want.has(key))order.set(key,i)});
  const results=[];
  for(const {item,candidates} of specs){
    const p=BigInt(item.smaller_order),kp=BigInt(item.key);
    for(const kq of candidates){const q=BigInt(order.get(kq));if(q<=p)continue;
      const exponents=[];
      for(let r=weighted.base_minimum_exponent;r<item.sufficient_exponent;r++){
        const m=1n<<BigInt(r),a=p*m,b=q*m;
        // Check overlap of [Kp*(1+1/a),(Kp+2)*a/(a-2)] and analogous q.
        if(kp*(a+1n)*(b-2n)<=(kq+2n)*b*a &&
           kq*(b+1n)*(a-2n)<=(kp+2n)*a*b)exponents.push(r);
      }
      results.push({p:Number(p),q:Number(q),kp:String(kp),kq:String(kq),exponents});
    }
  }
  return results;
}

module.exports = {weightedSeparation, possiblePairs};

if (require.main === module) {
  console.log(JSON.stringify(weightedSeparation(Number(process.argv[2] || 13333335)), null, 2));
}
