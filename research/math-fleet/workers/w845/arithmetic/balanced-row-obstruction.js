"use strict";

// node balanced-row-obstruction.js
// Words may contain 33 bits. Arithmetic powers, division and floors keep
// them exact without the 32-bit truncation of JavaScript bit shifts.
// Generate every balanced finite sign word by appending its next letter.
// Two windows of the same length may differ by at most two in their sign sums.
function language(n) {
  let words = [[1]];
  for (let length = 1; length <= n; length++) {
    const next = [];
    for (const word of words) for (const sign of [1,-1]) {
      const q = [...word,sign];
      let suffix = 0, valid = true;
      for (let width = 1; width <= length && valid; width++) {
        suffix += q[length-width+1];
        let total = suffix;
        for (let start = length-width; start >= 1; start--) {
          total += q[start] - q[start+width];
          if (Math.abs(total-suffix) > 2) { valid = false; break; }
        }
      }
      if (valid) next.push(q);
    }
    words = next;
  }
  return words;
}

// Compute the sign words of mechanical rotations independently. Vertical
// boundary order changes only at slopes of denominator at most n, so sample
// each such slope and one mediant in each intervening open interval.
function mechanicalWords(n) {
  function gcd(a,b) { while (b) [a,b] = [b,a%b]; return a; }
  const slopes = [];
  for (let b = 1; b <= n; b++) for (let a = 0; a <= b; a++) {
    if (gcd(a,b) === 1) slopes.push([a,b]);
  }
  slopes.sort((u,v) => u[0]*v[1] - v[0]*u[1]);
  const sampled = slopes.slice();
  for (let i = 1; i < slopes.length; i++) {
    sampled.push([slopes[i][0]+slopes[i-1][0], slopes[i][1]+slopes[i-1][1]]);
  }
  const words = new Set();
  for (const [a,b] of sampled) {
    const intercepts = new Set();
    for (let j = 0; j <= n; j++) intercepts.add(((b-j*a)%b+b)%b);
    for (const z of intercepts) {
      let word = 0, old = 0;
      for (let j = 1; j <= n; j++) {
        const next = Math.floor((j*a+z)/b);
        if (next !== old) word += 2**(j-1);
        old = next;
      }
      words.add(word);
    }
  }
  return [...words];
}

function partitionAudit(horizon) {
  const opts=[null], offset=[0], selected=new Int8Array(9*(horizon+1));
  const lens=[0];for(let k=1;k<=9;k++) { lens[k]=Math.floor(horizon/k);opts[k]=mechanicalWords(lens[k]);offset[k]=(k-1)*(horizon+1); }
  const terms=Array.from({length:horizon+1},()=>[]);
  function partitions(k,n,factors) {
    if(k>9){if(factors.length>1)terms[n].push(factors.slice());return;}
    partitions(k+1,n,factors);
    for(let m=1;n+k*m<=horizon;m++){
      factors.push(offset[k]+m);partitions(k+1,n+k*m,factors);factors.pop();
    }
  }
  partitions(1,0,[]);
  const counts=Array(horizon+1).fill(0);counts[0]=1;
  const histogram={};let example=null;
  function visit(n) {
    let base=0;for(const part of terms[n]){
      let sign=1;for(const index of part)sign*=selected[index];
      base+=sign;
    }
    const rows=[];
    for(let k=1;k<=9;k++)if(n%k===0){
      const m=n/k, old=opts[k], groups=[[],[]];
      for(const word of old)groups[Math.floor(word/2**(m-1))%2].push(word);
      rows.push([k,m,old,groups]);
    }
    function extend(i,value) {
      if(i===rows.length) {
        if(n===horizon)histogram[value]=(histogram[value]||0)+1;
        if(Math.abs(value)>1)return;
        counts[n]++;
        if(n===horizon-1&&!example)example=opts.slice(1).map(words=>words[0]);
        if(n<horizon)visit(n+1);
        return;
      }
      const [k,m,old,groups]=rows[i];for(let bit=0;bit<2;bit++){
        if(!groups[bit].length)continue;
        const sign=bit?-1:1;
        selected[offset[k]+m]=sign;opts[k]=groups[bit];
        extend(i+1,value+sign);
      }
      opts[k]=old;
    }
    extend(0,base);
  }
  visit(1);
  return {counts,histogram,example,distinct_row_word_counts:opts.slice(1).map(r=>r.length)};
}
function trieAudit(horizon) {
  const rows = [], partial = [], heads = [null];
  for (let k = 0; k <= 9; k++) {
    rows[k] = Array(k ? 1 + Math.floor(horizon/k) : 1).fill(0);
    partial[k] = Array(horizon + 1).fill(0);
    partial[k][0] = rows[k][0] = 1;
    if (!k) continue;
    const root = [null,null];
    for (const word of language(Math.floor(horizon/k))) {
      let node = root;
      for (const sign of word.slice(1)) {
        const bit = Number(sign < 0);
        if (!node[bit]) node[bit] = [null,null];
        node = node[bit];
      }
    }
    heads.push(root);
  }
  const counts = Array(horizon+1).fill(0);
  counts[0] = 1;
  const histogram = {};
  function visit(d) {
    const changed = [], free = [], old = [], forced = Array(10).fill(0);
    for (let k = 1; k <= 9; k++) {
      if (d % k !== 0) continue;
      changed.push(k);
      const head = heads[k];
      old.push(head);
      if (head[0] && head[1]) free.push(k);
      else forced[k] = head[0] ? 1 : -1;
      rows[k][d/k] = 0;
    }
    const base = Array(10).fill(0);
    for (let k = 1; k <= 9; k++) {
      base[k] = base[k-1];
      for (let m = 1; k*m <= d; m++) base[k] += rows[k][m]*partial[k-1][d-k*m];
    }
    for (let mask = 0; mask < 2**free.length; mask++) {
      const values = forced.slice();
      free.forEach((k,i) => { values[k] = (mask >> i) & 1 ? -1 : 1; });
      let c = base[9];
      for (const k of changed) c += values[k];
      if (d === horizon) histogram[c] = (histogram[c] || 0) + 1;
      if (Math.abs(c) > 1) continue;
      counts[d]++;
      let delta = 0;
      for (let k = 1; k <= 9; k++) {
        delta += values[k];
        partial[k][d] = base[k] + delta;
      }
      changed.forEach((k,i) => {
        rows[k][d/k] = values[k];
        heads[k] = old[i][Number(values[k] < 0)];
      });
      if (d < horizon) visit(d+1);
    }
    changed.forEach((k,i) => { heads[k] = old[i]; });
  }
  visit(1);
  return {counts, histogram};
}


function certificate() {
  const horizon = 33;
  const language_counts = [];
  for (const n of new Set(Array.from({length:9},(_,i) => Math.floor(horizon/(i+1))))) {
    const mechanical = new Set(mechanicalWords(n));
    const balanced = language(n);
    if (balanced.length !== mechanical.size) throw Error("different language sizes");
    for (const row of balanced) {
      let word = 0;
      for (let j = 1; j <= n; j++) if (row[j] < 0) word += 2**(j-1);
      if (!mechanical.has(word)) throw Error("missing mechanical word");
    }
    language_counts.push({positive_multiplicities:n,distinct_sign_words:mechanical.size});
  }
  const partition = partitionAudit(horizon), trie = trieAudit(horizon);
  if (JSON.stringify(partition.counts) !== JSON.stringify(trie.counts)
      || Object.keys({...partition.histogram,...trie.histogram}).some(k => partition.histogram[k] !== trie.histogram[k])
      || Object.keys(partition.histogram).length !== 3 || partition.histogram[-4] !== 4
      || partition.histogram[4] !== 8 || partition.histogram[6] !== 2
      || partition.counts[32] !== 13 || partition.counts[33] !== 0) throw Error("certificate mismatch");
  return {horizon,language_counts,surviving_prefix_tuples:partition.counts,
    final_coefficient_histogram:partition.histogram,witness_row_words_through_32:partition.example};
}

module.exports = {certificate};
if (require.main === module) process.stdout.write(JSON.stringify(certificate(), null, 2) + "\n");
