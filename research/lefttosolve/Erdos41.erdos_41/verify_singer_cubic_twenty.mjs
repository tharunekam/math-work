// Run with Node.js and no packages.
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

function seededSearch(seed, target, num, den, budget, allResults = false) {
  const cap = Array.from({length:target+1},(_,i)=>Math.floor(num*i**3/den));
  const counts=Array(target+1).fill(0), survivors=[];
  let stopped=false, visited=0, complete=0;
  function find(row, single, pair, triple) {
    if (stopped) return;
    if (++visited>budget) {stopped=true;return;}
    const depth=row.length;
    counts[depth]++;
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
    survivors,budget_exhausted:visited>budget,fully_explored:visited<=budget && (complete===0||allResults)};
}

const chart = singerDeadline(7, 8);
const seed = chart.records.find(v => v.u === 269 && String(v.z) === '1,1,6');
if (!seed) throw Error('q=7 chart missing');
const result = seededSearch(seed.row, 20, 1, 1, 400000);
const row = result.survivors[0];
if (!row || String(row) !== '0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826') throw Error('different witness');
const sums = new Set();
for (let i=0;i<20;i++) for (let j=i;j<20;j++) for (let k=j;k<20;k++) {
  const value = row[i] + row[j] + row[k];
  if (sums.has(value)) throw Error('collision at '+value);
  sums.add(value);
}
if (sums.size !== 1540 || !row.every((a,i) => 392*a <= 389*(i+1)**3) ||
    392*row[13] !== 389*14**3) throw Error('price failed');
console.log(JSON.stringify({row, price:[389,392], critical_rank:14,
  triple_count:sums.size, chart:seed, visits:result.visited},null,2));
