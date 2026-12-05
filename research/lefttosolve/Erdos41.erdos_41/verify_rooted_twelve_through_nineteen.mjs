#!/usr/bin/env node
import {readFileSync} from 'node:fs';

function seededPrices(seed, target, num, den, budget, allResults = false) {
  const cap = Array.from({length:target+1},(_,i)=>Math.floor(num*i**3/den));
  const counts=Array(target+1).fill(0), survivors=[];
  const optimum=Array(target+1).fill(null);
  let stopped=false, visited=0, complete=0;
  function find(row, single, pair, triple) {
    if (stopped) return;
    if (++visited>budget) {stopped=true;return;}
    const depth=row.length;
    counts[depth]++;
    let a=0,b=1;
    for(let i=0;i<depth;i++)if(row[i]*b > a*(i+1)**3){a=row[i];b=(i+1)**3}
    let old=optimum[depth];
    if(!old||a*old.denominator<old.numerator*b) {
      const gcd=(x,y)=>y===0?x:gcd(y,x%y),g=gcd(a,b);
      old=optimum[depth]={numerator:a/g,denominator:b/g,count:0,examples:[]};
    }
    if(a*old.denominator===old.numerator*b) {
      old.count++;
      if(old.examples.length<12)old.examples.push([...row]);
    }
    if(depth===target) {
      complete++;
      if(survivors.length<8) survivors.push([...row]);
      if(!allResults) stopped=true;
      return;
    }
    const top=cap[depth+1];
    let two=0n,one=0n;
    for(const x of row) two |= triple >> BigInt(x);
    for(const x of row) one |= two >> BigInt(x);
    const high=(1n<<BigInt(top+1))-1n,low=(1n<<BigInt(row[depth-1]+1))-1n;
    let options=high & ~(one|low);
    while(options>0n && !stopped) {
      const bit=options&-options,x=bit.toString(2).length-1,s=BigInt(x);
      options-=bit;
      if((two & (1n<<(2n*s)))!==0n)continue;
      const nextSingle=single|bit,nextPair=pair|(nextSingle<<s),nextTriple=triple|(nextPair<<s);
      row.push(x);find(row,nextSingle,nextPair,nextTriple);row.pop();
    }
  }
  let single=0n,pair=0n,triple=0n;
  for (const x of seed){const shift=BigInt(x);single|=1n<<shift;pair|=single<<shift;triple|=pair<<shift;}
  find([...seed],single,pair,triple);
  return {target,price:[num,den],visited,depth_counts:counts.slice(seed.length),complete,
    optimum:optimum.slice(seed.length),survivors,budget_exhausted:visited>budget,fully_explored:visited<=budget && (complete===0||allResults)};
}

function signedRootedAudit(seed, target, numerator, denominator) {
  const caps = Array.from({length: target + 1}, (_, i) => Math.floor(numerator*i**3/denominator));
  const ceiling = BigInt(caps[target]);
  const hist = Array(target+1).fill(0);
  const best = Array(target+1).fill(null);
  function update(grid, x) {
    const upper = BigInt(x), lower = ceiling - upper;
    const next = [...grid];
    for (let i = 0; i <= 3; i++) {
      for (let j = 1; j <= 2; j++) {
        const k = 3*i+j;
        next[k] |= next[k-1]<<lower;
      }
    }
    for (let i = 1; i <= 3; i++) {
      for (let j = 0; j <= 2; j++) {
        const k = 3*i+j;
        next[k] |= next[k-3]<<upper;
      }
    }
    return next;
  }
  function record(row) {
    const depth = row.length;
    let ia = 0;
    for (let k=1;k<depth;k++) if (row[k]*(ia+1)**3>row[ia]*(k+1)**3) ia=k;
    const a=row[ia], b=(ia+1)**3;
    const old = best[depth];
    if (!old || a*old.b<old.a*b) best[depth]={a,b,critical:ia+1,count:1,row:[...row]};
    else if (a*old.b===old.a*b) old.count++;
  }
  function visit(row, grid) {
    const length=row.length;
    hist[length]++;
    record(row);
    if(length===target) return;
    const all=(1n<<BigInt(caps[length+1]+1))-1n,lower=(1n<<BigInt(row[length-1]+1))-1n;
    let choices=all&~(lower|(grid[11]>>(2n*ceiling)));
    const twice=grid[10]>>ceiling;
    while(choices>0n) {
      const j=choices.toString(2).length-1, bit=1n<<BigInt(j);
      choices-=bit;
      if(twice & (bit*bit)) continue;
      row.push(j);visit(row, update(grid,j));row.pop();
    }
  }
  let grid=Array(12).fill(0n);grid[0]=1n;
  for (const x of seed) grid=update(grid,x);
  visit([...seed],grid);
  return {depth_counts:hist.slice(seed.length),optimum:best.slice(seed.length)};
}

function replay(target = 19) {
  if (target !== 19 && target !== 20) throw new Error('Expected target 19 or 20');
  const input = JSON.parse(readFileSync(new URL("./rank12-low-price-spectrum.json", import.meta.url), "utf8"));
  return input.price_levels.map((level, index) => {
    const seed = level.row, num = index === 2 ? 11 : target === 20 ? 21 : 1,
          den = index === 2 ? 10 : target === 20 ? 20 : 1;
    const a = seededPrices(seed, target, num, den, 1000000, true);
    const b = signedRootedAudit(seed, target, num, den);
    if (!a.fully_explored || JSON.stringify(a.depth_counts) !== JSON.stringify(b.depth_counts)) {
      throw new Error("incomplete or different frontier");
    }
    const answers = a.optimum.slice(1).map((cost, k) => {
      const other = b.optimum[k+1];
      if (other.a*cost.denominator !== other.b*cost.numerator || other.count !== cost.count ||
          cost.count !== 1 || JSON.stringify(other.row) !== JSON.stringify(cost.examples[0])) {
        throw new Error("inconsistent minimizer at " + (k+13));
      }
      return {depth: k+13, numerator: cost.numerator, denominator: cost.denominator,
              multiplicity: cost.count, critical_rank: other.critical, row: other.row};
    });
    if (target === 20) {
      return {seed_12: seed, fixed_verification_cap: [num,den],
              complete_frontier_by_depth_12_to_20: a.depth_counts, minimax_at_20: answers.at(-1)};
    }
    return {seed_12: seed, fixed_verification_cap: [num,den],
            complete_frontier_by_depth_12_to_19: a.depth_counts, minimax_by_depth_13_to_19: answers};
  });
}
console.log(JSON.stringify(replay(process.argv[2] === '--twenty' ? 20 : 19), null, 2));
