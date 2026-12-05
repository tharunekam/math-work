function seededPrices(seed, target, num, den, budget, allResults = false,period=1,residues=[0]) {
  const cap = Array.from({length:target+1},(_,i)=>Math.floor(num*i**3/den));
  let pattern=0n;const good=new Set(residues);for(let i=0;i<=cap[target];i++)if(good.has(i%period))pattern|=1n<<BigInt(i);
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
    let options=pattern & high & ~(one|low);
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

const roots=[{"q":8,"seed":[0,7,17,19,62,144,190,381,543]},{"q":8,"seed":[0,3,15,38,63,155,255,438,584]},{"q":8,"seed":[0,4,7,51,87,104,196,333,554]},{"q":8,"seed":[0,1,4,16,39,64,156,256,439]},{"q":8,"seed":[0,2,8,32,78,128,293,312,512]},{"q":9,"seed":[0,5,22,30,103,172,173,381,435,551]},{"q":9,"seed":[0,5,9,30,53,186,223,336,435,759]},{"q":9,"seed":[0,3,10,62,112,145,253,275,291,621]},{"q":9,"seed":[0,1,4,13,40,102,121,273,307,364]},{"q":9,"seed":[0,3,12,39,101,120,272,306,363,819]},{"q":9,"seed":[0,7,27,28,88,91,271,280,509,714]},{"q":9,"seed":[0,8,26,47,96,157,195,278,450,665]},{"q":25,"seed":[0,8,22,40,81,110,200,405,550,1000]}];
const rows=roots.map(({q,seed})=>{const h=seededPrices(seed,21,1,1,30000000,true);if(!h.fully_explored)throw Error("incomplete tree");return {q,seed,visited:h.visited,depth_counts:h.depth_counts,maximum_rank:seed.length+h.depth_counts.findLastIndex(x=>x>0),depth19_examples:h.optimum[19-seed.length]?.examples??[]};});
console.log(JSON.stringify(rows,null,2));
