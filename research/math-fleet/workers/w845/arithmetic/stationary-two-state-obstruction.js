"use strict";

// node stationary-two-state-obstruction.js
// For the partition audit, a row word is an unsigned integer whose bit m-1
// flags a negative coefficient at positive multiplicity m. The constant is +1.
// For the trie audit, words are literal arrays of signs. Both searches allow
// either binary reading direction independently in each row.
function finiteWords(length, edgeLabels, independentFinals) {
  const set = new Set();
  const arrows = edgeLabels ? [-2,-1,1,2] : [1,2];
  const terminals = independentFinals ? [[1,1],[1,-1],[-1,1],[-1,-1]] : [[1,1],[1,-1]];
  for (const a of arrows) for (const b of arrows) for (const c of arrows) for (const d of arrows) {
    const steps = [[a,b],[c,d]];
    for (const last of terminals) for (const reverse of [false,true]) {
      let word = 0;
      for (let n=1; n<=length; n++) {
        const digits = n.toString(2);
        let value=1, state=0;
        for (let i=0; i<digits.length; i++) {
          const bit = Number(digits[reverse ? digits.length-i-1 : i]);
          const step = steps[state][bit];
          if(step<0)value=-value;
          state=Math.abs(step)-1;
        }
        if(value*last[state]<0)word += 2**(n-1);
      }
      set.add(word);
    }
  }
  return [...set];
}
function partitionAudit(horizon, edges, full) {
  const opts=[null], offset=[0], selected=new Int8Array(9*(horizon+1));
  const lens=[0];for(let k=1;k<=9;k++) { lens[k]=Math.floor(horizon/k);opts[k]=finiteWords(lens[k],edges,full);offset[k]=(k-1)*(horizon+1); }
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
      for(const word of old)groups[(word>>>(m-1))&1].push(word);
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

// An independent generation of the signed languages uses separate transition,
// emission and terminal bit masks. Store the finite words in nine prefix tries.
function language(n, edges, independentFinals) {
  const words = new Map();
  for (let invert = 0; invert <= Number(independentFinals); invert++) {
    for (let order = 0; order < 2; order++) {
      for (let transitions = 0; transitions < 16; transitions++) {
        for (let labels = 0; labels < (edges ? 16 : 1); labels++) {
          for (let final = 0; final < 2; final++) {
            const signs = [1];
            for (let m = 1; m <= n; m++) {
              const digits = m.toString(2);
              let state = 0, negative = invert;
              for (let i = 0; i < digits.length; i++) {
                const bit = Number(digits[order ? digits.length - i - 1 : i]);
                const slot = 2 * state + bit;
                negative ^= (labels >> slot) & 1;
                state = (transitions >> slot) & 1;
              }
              negative ^= state & final;
              signs.push(negative ? -1 : 1);
            }
            words.set(signs.join(","), signs);
          }
        }
      }
    }
  }
  return [...words.values()];
}

function trieAudit(horizon, edges, independentFinals) {
  const rows = [], partial = [], heads = [null];
  for (let k = 0; k <= 9; k++) {
    rows[k] = Array(k ? 1 + Math.floor(horizon/k) : 1).fill(0);
    partial[k] = Array(horizon + 1).fill(0);
    partial[k][0] = rows[k][0] = 1;
    if (!k) continue;
    const root = [null,null];
    for (const word of language(Math.floor(horizon/k), edges, independentFinals)) {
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
  const cases = [
    [23, false, false, 8], [25, true, false, 43],
    [23, false, true, 46], [26, true, true, 197]
  ];
  return cases.map(([horizon, edgeLabels, independentFinals, expectedLast]) => {
    const partition = partitionAudit(horizon, edgeLabels, independentFinals);
    const trie = trieAudit(horizon, edgeLabels, independentFinals);
    if (JSON.stringify(partition.counts) !== JSON.stringify(trie.counts)
        || Object.keys({...partition.histogram, ...trie.histogram}).some(
          k => partition.histogram[k] !== trie.histogram[k])
        || partition.counts[horizon] !== 0 || partition.counts[horizon-1] !== expectedLast) {
      throw Error("independent enumerations disagree");
    }
    return {horizon, transition_signs: edgeLabels, independent_terminal_signs: independentFinals,
      surviving_word_prefix_tuples: partition.counts,
      final_coefficient_histogram: partition.histogram,
      witness_row_words_through_previous_degree: partition.example,
      candidate_word_counts_per_row: partition.distinct_row_word_counts};
  });
}

module.exports = {certificate};
if (require.main === module) process.stdout.write(JSON.stringify(certificate(), null, 2) + "\n");
