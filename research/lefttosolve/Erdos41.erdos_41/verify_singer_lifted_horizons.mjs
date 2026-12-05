// Complete row enumeration in ordinary and signed sum coordinates.
function singerDeadline(q, minSeed=10) {
  const q2=q*q,q3=q2*q,q4=q3*q,v=(q4-1)/(q-1);
  const mod=x=>(x%q+q)%q;
  function step(z,coeff) {
    const a=z%q,b=Math.floor(z/q)%q,c=Math.floor(z/q2)%q,d=Math.floor(z/q3);
    return mod(-d*coeff[0])+q*mod(a-d*coeff[1])+q2*mod(b-d*coeff[2])+q3*mod(c-d*coeff[3]);
  }
  let polynomial=null;
  for(let a3=0;a3<q&&!polynomial;a3++)for(let a2=0;a2<q&&!polynomial;a2++)
    for(let a1=0;a1<q&&!polynomial;a1++)for(let a0=1;a0<q&&!polynomial;a0++){
      const C=[a0,a1,a2,a3];let z=1,n=0;
      do{z=step(z,C);n++}while(z!==1&&n<q4);
      if(z===1&&n===q4-1)polynomial=C;
    }
  if(!polynomial)throw new Error("primitive quartic not found");
  const log=new Int32Array(q4);log.fill(-1);
  let point=1;
  for(let i=0;i<q4-1;i++){if(log[point]!==-1||point===0)throw Error("primitive cycle failure");log[point]=i;point=step(point,polynomial);}
  if(point!==1)throw new Error("cycle did not close");
  const gcd=(a,b)=>b===0?a:gcd(b,a%b);
  const units=[];for(let u=1;u<v;u++)if(gcd(u,v)===1)units.push(u);
  const seeds=new Map(),hist=Array(Math.min(20,q+1)+1).fill(0);
  let lines=0,changes=0;
  for(let c1=0;c1<q;c1++)for(let c2=0;c2<q;c2++)for(let c3=0;c3<q;c3++){
    if((c1||c2||c3)!==1)continue;
    const z=c1*q+c2*q2+c3*q3;
    if(log[z]%(q2+1)===0)continue;
    const column=[0];for(let a=0;a<q;a++)column.push(log[z+a]%v);
    if(new Set(column).size!==q+1)throw new Error("duplicate point");
    lines++;
    for(const u of units){
      changes++;
      const r=column.map(x=>(x*u)%v).sort((a,b)=>a-b);
      let k=0;
      while(k<Math.min(20,r.length) && r[k]<=(k+1)**3)k++;
      hist[k]++;
      if(k>=minSeed){
        const prefix=r.slice(0,k);
        const key=prefix.join(",");
        if(!seeds.has(key))seeds.set(key,{row:prefix,z:[c1,c2,c3],u});
      }
    }
  }
  return {q,modulus:v,poly:polynomial,lines,units:units.length,presentations:changes,prefix_histogram:hist,seed_count:seeds.size,records:[...seeds.values()]};
}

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

function signedRootedAudit(seed, target, numerator, denominator, period=1, residues=[0]) {
  const caps = Array.from({length: target + 1}, (_, i) => Math.floor(numerator*i**3/denominator));
  const ceiling = BigInt(caps[target]);
  const good=new Set(residues);let mask=0n;
  for(let i=0;i<=caps[target];i++)if(good.has(i%period))mask|=1n<<BigInt(i);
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
    let choices=mask&all&~(lower|(grid[11]>>(2n*ceiling)));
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

const results=[];
for(const q of [7,5,3,2]){
  const family=singerDeadline(q,q+1), charts=[];
  for(const item of family.records){
    const seed=item.row, a=seededPrices(seed,21,1,1,1700000,true,family.modulus,seed);
    if(!a.fully_explored)throw Error('incomplete ordinary traversal');
    let last=0;for(let t=0;t<a.optimum.length;t++)if(a.optimum[t])last=t;
    const h=seed.length+last, b=signedRootedAudit(seed,h+1,1,1,family.modulus,seed);
    const counts=a.depth_counts.slice(0,last+2);
    if(JSON.stringify(b.depth_counts)!==JSON.stringify(counts))throw Error('different signed frontier');
    const row=a.optimum[last].examples[0],sums=new Set();
    for(let i=0;i<h;i++)for(let j=i;j<h;j++)for(let k=j;k<h;k++){
      const s=row[i]+row[j]+row[k];if(sums.has(s))throw Error('collision');sums.add(s);
    }
    if(!row.every((x,i)=>seed.includes(x%family.modulus)&&x<=(i+1)**3))throw Error('residue or rank');
    charts.push({seed,maximum:h,counts,maximal_witness:row});
  }
  results.push({q,period:family.modulus,charts});
}
console.log(JSON.stringify(results,null,2));
