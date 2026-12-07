'use strict';

function advanceRow(row, mask) {
  return (row ^ ((row << 1) | (row << 2))) & mask;
}

function advanceTracks(a, b, mask) {
  const aa = (a ^ ((a | b) << 1)) & mask;
  return [aa, (b ^ (aa | (b << 1))) & mask];
}

function encode(row, width) {
  const mask = 2 ** (2 * width - 1) - 1;
  let a = 0, b = 1;
  for (let i = 1; i < width; i++) {
    a |= ((row >>> (2*i-1)) & 1) << i;
    b |= ((row >>> (2*i)) & 1) << i;
    row = advanceRow(row, mask);
  }
  return [a,b];
}

function decode(a,b,width) {
  const mask = 2 ** width - 1;
  let row = 1;
  for (let i = 1; i < width; i++) {
    row |= ((a >>> i) & 1) << (2*i-1);
    row |= ((b >>> i) & 1) << (2*i);
    [a,b] = advanceTracks(a,b,mask);
  }
  return row;
}

function replay() {
  const widths = [];
  for (let width = 1; width <= 11; width++) {
    const rowMask = 2 ** (2*width-1) - 1, trackMask = 2 ** width - 1;
    const images = new Set();
    for (let row = 1; row <= rowMask; row += 2) {
      const [a,b] = encode(row,width);
      if ((a & 1) || !(b & 1) || decode(a,b,width) !== row) throw Error('Inverse failure');
      images.add(a + (b << width));
      const [aa,bb] = encode(advanceRow(row,rowMask),width);
      const [aaa,bbb] = advanceTracks(aa,bb,trackMask);
      if (a !== aaa || b !== bbb) throw Error('Time direction failure');
    }
    const count = (rowMask+1)/2;
    if (images.size !== count) throw Error('Image count failure');
    widths.push({sites:width, normalizedRows:count, directionChecks:count});
  }
  const mask = (1 << 12) - 1;
  let states = 0;
  for (let start = 1; start <= mask; start += 2) {
    let row = start;
    for (let t=0; t<64; t++) row = advanceRow(row,mask);
    if (row !== start) throw Error('64-step base failure');
    states++;
  }
  return {widths, base64:{rowBits:12, normalizedRows:states, ticksPerRow:64, exactTicks:64*states}};
}

module.exports = {replay};
if (require.main === module) {
  require('node:assert/strict').deepEqual(replay(),require('./time-reversal-receipt.json'));
  console.log('Verified all 1,398,101 conjugacy tests and all 2,048 normalized base returns.');
}
