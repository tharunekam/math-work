'use strict';
const assert = require('node:assert/strict');
const seq = n => Array.from({length: n}, (_, i) => i);
function pop(x) {
  let count = 0;
  while (x) { x &= x - 1; count++; }
  return count;
}
function span(vectors) {
  const values = new Set([0]);
  for (const v of vectors)
    for (const w of [...values]) values.add(v ^ w);
  return values;
}
function cube(n) {
  const vertices = seq(1 << n), axes = seq(n), index = axes.map(() => []);
  let count = 0;
  for (const i of axes) for (const x of vertices)
    if (!(x & (1 << i))) index[i][x] = index[i][x ^ (1 << i)] = count++;
  return {n, axes, vertices, index, count};
}
function data(Q, bits) {
  const {axes, vertices, index} = Q;
  const row = (i, x) => bits[index[i][x]];
  const faces = [], spaces = axes.map(() => []);
  for (const i of axes) for (const j of axes.slice(i + 1)) {
    const patterns = vertices.map(x => row(i,x) + row(i,x ^ (1<<j)) +
                                       row(j,x) + row(j,x ^ (1<<i)));
    const parity = patterns.map(s => s % 2);
    for (const w of vertices.slice(1)) {
      const coefficient = vertices.reduce((sum,x) =>
        sum + (((pop(x & w) + parity[x]) % 2) ? -1 : 1), 0);
      if (coefficient) { spaces[i].push(w); spaces[j].push(w); }
    }
    faces.push({i,j,patterns,parity});
  }
  return {row,faces,spaces: spaces.map(v => span(v))};
}
function q3() {
  const Q = cube(3), V = Q.vertices;
  const predictors = new Set();
  // For each axis choose one private character vanishing at that axis, or zero.
  const choices = Q.axes.map(i => V.filter(w => !(w & (1<<i))));
  const pairs = [[0,1],[0,2],[1,2]];
  for (const a of choices[0]) for (const b of choices[1]) for (const c of choices[2]) {
    const chars = [a,b,c];
    let options = [0];
    pairs.forEach(([i,j], p) => {
      const canVary = chars[i] !== 0 && chars[i] === chars[j];
      const bits = canVary ? [0,1,2,3] : [0,3];
      options = options.flatMap(old => bits.map(y => old | (y << (2*p))));
    });
    for (const field of options) predictors.add(field);
  }
  const partitions = [[7],[1,6],[2,5],[4,3],[1,2,4]];
  let legal = 0, rankOne = 0, legalRankOne = 0, robust = 0, blockChecks = 0, subsetErrorChecks = 0;
  let bianchi = 0, maxLegalRank = 0;
  for (let mask=0; mask<4096; mask++) {
    const bits=seq(Q.count).map(e => (mask>>e)&1);
    const {row,faces,spaces}=data(Q,bits);
    let field=0;
    const empty=faces.reduce((sum,f,p) => {
      const k=3-f.i-f.j;
      field |= (f.parity[0] | (f.parity[1<<k]<<1)) << (2*p);
      return sum+f.patterns.filter(s=>!s).length;
    },0);
    const changes=pairs.reduce((z,_,p)=>z+(((field>>(2*p))^(field>>(2*p+1)))&1),0);
    assert.ok(changes===0 || changes===2); bianchi++;
    const rank=Math.max(...spaces.map(s=>Math.log2(s.size)));
    assert.equal(rank<=1,changes===0);
    rankOne+=+(rank<=1);
    for (const g of predictors) {
      // Gamma=changes/3, pair error=pop(field XOR g)/6.
      assert.ok(changes <= 2*pop(field^g));
      robust++;
    }
    if (faces.some(f=>f.patterns.includes(4))) continue;
    legal++; legalRankOne+=+(rank<=1); maxLegalRank=Math.max(maxLegalRank,rank);
    for (let selected=1;selected<8;selected++) {
      const biasNumerator=Q.axes.filter(i=>(selected>>i)&1).reduce((s,i)=>
        s+Math.max(0,V.reduce((sum,x)=>sum+2*row(i,x)-1,0)),0);
      for(const constPattern of seq(8)){
        let errorSum=0;
        faces.forEach((f,p)=>{
          if((selected>>f.i&1)&&(selected>>f.j&1))
            errorSum+=pop(((field>>(2*p))&3)^(((constPattern>>p)&1)*3));
        });
        // For this subset root average Gram error is its ordered-pair error sum.
        assert.ok(biasNumerator**2 <= V.length**2*(pop(selected)+errorSum));
        subsetErrorChecks++;
      }
    }
    const totalBias=2*bits.reduce((s,x)=>s+x,0)/Q.count-1;
    for (const partition of partitions) {
      const ambiguity=(f,J)=>{
        const outside=7^J;
        let bad=0;
        for(const base of V.filter(x=>(x&J)===0)){
          const sample=V.filter(x=>(x&outside)===base), yes=sample.reduce((s,x)=>s+f.parity[x],0);
          bad+=Math.min(yes,sample.length-yes);
        }
        return bad/V.length;
      };
      let intra=0, cross=0;
      for (const J of partition) {
        let inside=0;
        for (const f of faces) if ((J>>f.i&1)&&(J>>f.j&1)) inside+=2*ambiguity(f,J);
        intra+=Math.sqrt(pop(J)+inside);
      }
      for (const f of faces) {
        const Ji=partition.find(J=>J>>f.i&1), Jj=partition.find(J=>J>>f.j&1);
        cross+=ambiguity(f,Ji|Jj);
      }
      assert.ok(totalBias+empty/(3*V.length)<=intra/3+cross/3+1e-12);
      blockChecks++;
    }
  }
  assert.equal(rankOne,2**(2**3-1+3));
  assert.equal(predictors.size,32);
  return {graphs:4096,legal,rankOne,legalRankOne,maxLegalRank,predictors:predictors.size,
          bianchi,rankOneErrorBounds:robust,partitionBounds:blockChecks,subsetErrorChecks};
}
function example(n) {
  const Q=cube(n), cut=Math.floor(n/3), cut2=Math.floor(2*n/3);
  const B=((1<<cut2)-1)^((1<<cut)-1), C=((1<<n)-1)^((1<<cut2)-1);
  const bits=[];
  for(const i of Q.axes) for(const x of Q.vertices) if(!(x&(1<<i)))
    bits[Q.index[i][x]]=(pop(x&((1<<i)-1))&1)^
      (i<cut ? ((pop(x&B)&1)*(pop(x&C)&1)) : 0);
  const {faces,spaces}=data(Q,bits);
  let flips=0;
  for(const {i,j,patterns,parity} of faces) for(const x of Q.vertices) {
    assert.ok(patterns[x]>=1 && patterns[x]<=3);
    const extra = i<cut && j>=cut ? (j<cut2 ? C : B) : 0;
    assert.equal(parity[x],1^(pop(x&extra)&1));
    for(const k of Q.axes) if(k!==i && k!==j) flips+=parity[x]^parity[x^(1<<k)];
  }
  assert.equal(flips,2*cut*(cut2-cut)*(n-cut2)*Q.vertices.length);
  const ranks=spaces.map(s=>Math.log2(s.size));
  assert.equal(Math.max(...ranks),2);
  return {n,ranks,changes:flips,tests:faces.length*(n-2)*Q.vertices.length};
}
function commonProjection() {
  const all = new Map();
  for(let generatorSet=0;generatorSet<256;generatorSet++){
    const points=[...span(seq(8).filter(v=>generatorSet>>v&1))].sort((a,b)=>a-b);
    all.set(points.reduce((m,v)=>m|(1<<v),0),points);
  }
  const spaces=[...all.keys()];
  const bayes=(mask,space)=>{
    const buckets=new Map();
    for(const x of seq(8)){
      const tag=all.get(space).reduce((s,w,j)=>s|((pop(w&x)%2)<<j),0);
      if(!buckets.has(tag))buckets.set(tag,[0,0]);
      buckets.get(tag)[(mask>>x)&1]++;
    }
    return [...buckets.values()].reduce((s,[z,o])=>s+Math.min(z,o),0);
  };
  let checks=0;
  for(const mask of seq(256)){
    const errors=new Map(spaces.map(s=>[s,bayes(mask,s)]));
    for(const u of spaces)for(const v of spaces){
      assert.ok(errors.get(u&v)<=2*(errors.get(u)+errors.get(v)));
      checks++;
    }
  }
  return {spaces:spaces.length,checks};
}
console.log(JSON.stringify({q3:q3(),examples:[4,5,6,7,8].map(example),commonProjection:commonProjection()},null,2));
