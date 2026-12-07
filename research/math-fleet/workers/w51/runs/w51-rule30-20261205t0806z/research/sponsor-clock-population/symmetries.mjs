import {strict as assert} from "node:assert";

function bit(row, index) {
  return Number((row >> BigInt(index)) & 1n);
}

function reconstructColumns(gateWord, spatialPeriod) {
  const gate = [...gateWord].map(Number);
  const ticks = 2 * gate.length;
  const mask = (1n << BigInt(ticks)) - 1n;
  let previous = 0n;
  let column = 0n;
  for (let t = 0; t < ticks; t++) {
    if (t % 2 === 0 || gate[(t - 1) / 2] === 0) column |= 1n << BigInt(t);
  }

  const states = new Map();
  const columns = [];
  for (;;) {
    const pair = (previous << BigInt(ticks)) | column;
    if (states.has(pair)) {
      assert.equal(states.get(pair), 1);
      assert.equal(columns.length - 1, spatialPeriod);
      return columns.slice(0, spatialPeriod);
    }
    assert(columns.length < spatialPeriod + 2);
    states.set(pair, columns.length);
    columns.push(column);
    const shiftedTime = (column >> 1n) | ((column & 1n) << BigInt(ticks - 1));
    [previous, column] = [column, (shiftedTime ^ (column | previous)) & mask];
  }
}

function checkRing(columns, ticks) {
  const width = columns.length;
  const mask = (1n << BigInt(width)) - 1n;
  const rowAt = t => columns.reduce((row, c, i) => row | (BigInt(bit(c, t)) << BigInt(i)), 0n);
  const initial = rowAt(0);
  const rows = [];
  let row = initial;
  for (let t = 0; t < ticks; t++) {
    assert.equal(row, rowAt(t));
    rows.push(row.toString(16));
    const far = (row >> 1n) | ((row & 1n) << BigInt(width - 1));
    const near = ((row << 1n) & mask) | (row >> BigInt(width - 1));
    row = far ^ (row | near);
  }
  assert.equal(row, initial);
  for (let shift = 1; shift < width; shift++) {
    const translated = (initial >> BigInt(shift)) | ((initial << BigInt(width - shift)) & mask);
    assert.notEqual(translated, initial);
  }
  return rows;
}

function checkPhysical(seed, word, columns) {
  const width = columns.length;
  const ticks = 2 * word.length;
  const h = 2 * width + 2;
  const origin = h + 2;
  let row = (1n << BigInt(origin)) | (BigInt(seed) << BigInt(origin + 1));
  for (let j = 1; j <= h; j++) {
    if (bit(columns[(j - 1) % width], 0)) row |= 1n << BigInt(origin - j);
  }
  let comparisons = 0;
  for (let t = 0; t <= h; t++) {
    assert.equal(bit(row, origin), Number(t % 2 === 0));
    if (t % 2 === 1) assert.equal(bit(row, origin + 1), Number(word[((t - 1) / 2) % word.length]));
    for (let j = 1; j <= Math.min(width, h - t); j++) {
      assert.equal(bit(row, origin - j), bit(columns[j - 1], t % ticks));
      comparisons++;
    }
    row = (row << 1n) ^ (row | (row >> 1n));
  }
  return {full_line_center_samples: h + 1, full_line_western_samples: comparisons};
}

function certify(seed, gate, width, mass) {
  const columns = reconstructColumns(gate, width);
  assert.equal(columns.filter(c => bit(c, 0)).length, mass);
  const rows = checkRing(columns, 2 * gate.length);
  return {seed: String(seed), gate_word: gate, western_period: width, temporal_period: 2 * gate.length,
    black_sites_at_origin_time: mass, western_rows: rows, ...checkPhysical(seed, gate, columns),
    nontrivial_initial_row_rotations: []};
}
const results = [certify(28998, "00100", 155, 88), certify(1891, "0001010", 728, 389),
  certify(3793493, "0001010", 728, 389)];
assert.deepEqual(results[1].western_rows, results[2].western_rows);
function symmetries(v,advance,originalZeros,oddMass,assert){
  const width=v.western_period, ticks=v.temporal_period;
  const rows=v.western_rows.map(hex=>BigInt("0x"+hex)), mask=(1n<<BigInt(width))-1n;
  function readDeeper(row,d){
    const s=BigInt(d%width);
    return ((row>>s)|(row<<(BigInt(width)-s)))&mask;
  }
  const weights=rows.map(row=>row.toString(2).replace(/0/g,"").length);
  for(let t=0;t<ticks;t++){
    const black=t%2===0||v.gate_word[Math.floor(t/2)]==="0";
    assert.equal(black,!originalZeros.includes((t+ticks/2)%ticks));
    assert.equal(weights[t], t%2===0?v.black_sites_at_origin_time:oddMass);
    assert.equal(rows[t],readDeeper(rows[t%2],advance*Math.floor(t/2)));
  }
  let cases=0, hits=0;
  for(let i=0;i<ticks;i++)for(let j=0;j<ticks;j++){
    const allowed=(advance*(Math.floor(j/2)-Math.floor(i/2)+ticks))%width;
    for(let d=0;d<width;d++){
      const same=readDeeper(rows[i],d)===rows[j];
      assert.equal(same,i%2===j%2 && d===allowed);
      cases++; if(same)hits++;
    }
  }
  let prefix=0;
  for(let p=0;p<2;p++)for(let q=0;q<2;q++)for(let d=0;d<width;d++){
    if(p===q && d===0)continue;
    let i=0;
    const disagree=readDeeper(rows[p],d)^rows[q];
    assert.notEqual(disagree,0n);
    while(((disagree>>BigInt(i))&1n)===0n)i++;
    prefix=Math.max(prefix,i+1);
  }
  return {seed:v.seed,width,ticks,depth_shift_in_two_ticks:advance,whole_period_weights:weights,
    original_white_phase_shift:ticks/2,original_white_phase_weight:weights[ticks/2],
    all_time_space_translations:cases,equal_translations:hits,distinguishing_prefix_length:prefix};
}
const symmetry = [symmetries(results[0], 31, [0], 68, assert),
  symmetries(results[1], 312, [0, 4], 342, assert),
  symmetries(results[2], 312, [0, 4], 342, assert)];
console.log(JSON.stringify(symmetry, null, 2));
