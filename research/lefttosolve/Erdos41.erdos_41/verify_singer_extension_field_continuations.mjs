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

const roots=[[0,1,4,13,40,102,121,273,307,364],[0,1,4,16,39,64,156,256,439]];
const records=roots.map(seed=>({seed,...seededPrices(seed,21,1,1,17000000,true)}));
if(records.some(r=>!r.fully_explored||r.depth_counts.at(-2)!==0))throw Error('incomplete tree or rank20 leaf');
console.log(JSON.stringify(records,null,2));
