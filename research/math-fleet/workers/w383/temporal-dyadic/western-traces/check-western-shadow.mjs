import assert from "node:assert/strict";

function evolve(row, low, high) {
  const next = new Set();
  for (let z=low; z<=high; z++)
    if (row.has(z-1) !== (row.has(z) || row.has(z+1))) next.add(z);
  return next;
}

function westernWord(row, width) {
  let word=0;
  for (let j=1;j<=width;j++) if (row.has(-j)) word |= 1<<(j-1);
  return word;
}

function expected(d) {
  const patterns=[new Set(), new Set()];
  for (let threshold=0;threshold<=2*d;threshold++) {
    let w=0;
    for (let i=0;i<d;i++) {
      if (2*i>=threshold) w |= 1<<(2*i);
      if (2*i+1===threshold) w |= 1<<(2*i+1);
    }
    patterns[0].add(w);
  }
  let black=0;
  for (let i=0;i<d;i++) black |= 1<<(2*i+1);
  patterns[1].add(black);
  return patterns;
}

const results=[];
for (const d of [1,2,3,4]) {
  const h=2*d, width=2*h+1, mask=(1<<width)-1;
  const seen=[new Set(),new Set()];
  for(let input=0;input<=mask;input++) {
    const center=(input>>h)&1;
    let consistent=true, word=0, row=input;
    for(let j=1;j<=h;j++) word|=((input>>(h-j))&1)<<(j-1);
    for(let t=0;t<h;t++) {
      row=((row<<1)^(row|(row>>>1)))&mask;
      if (((row>>h)&1)!==center) {consistent=false;break;}
    }
    if (consistent) seen[center].add(word);
  }
  const legal=expected(d);
  for (let c=0;c<=1;c++) assert.deepEqual(seen[c],legal[c]);
  // Independent finite-seed construction for every white threshold.
  for (let threshold=0;threshold<=h;threshold++) {
    let row=new Set([threshold+1]);
    for(let i=0;i<d;i++) {
      if (2*i>=threshold) row.add(-(2*i+1));
      if (2*i+1===threshold) row.add(-(2*i+2));
    }
    const initial=westernWord(row,h);
    assert(legal[0].has(initial));
    for(let t=0;t<=h;t++) {
      assert(!row.has(0));
      assert.equal(row.has(1),t>=threshold);
      row=evolve(row,-h-t-2,threshold+2+t);
    }
  }
  results.push({western_width:h,cone_rows:mask+1,white_words:seen[0].size,black_words:seen[1].size});
}
console.log(JSON.stringify(results,null,2));
