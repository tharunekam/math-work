import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

export function verify(witness, prefixLength, fixedPrefix) {
  const n=witness.length;
  function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
  let numerator=0,denominator=1,tight=[];
  for(let i=0;i<n;i++) {
    if(i>0 && witness[i-1]>=witness[i]) throw Error("row is not strictly increasing");
    const power=(i+1)**3, cross=witness[i]*denominator-numerator*power;
    if(cross>0) {numerator=witness[i];denominator=power;tight=[i+1];}
    else if(cross===0) tight.push(i+1);
  }
  const g=gcd(numerator,denominator); numerator/=g; denominator/=g;
  const sums=new Set();
  for(let i=0;i<n;i++) for(let j=i;j<n;j++) for(let k=j;k<n;k++) {
    const z=witness[i]+witness[j]+witness[k];
    if(sums.has(z)) throw Error("repeated sorted triple sum");
    sums.add(z);
  }
  const caps=Array.from({length:n+1},(_,i)=>Math.floor((numerator*i**3-1)/denominator));
  const capMasks=caps.map(x=>x<0?0n:(1n<<BigInt(x+1))-1n);
  const row=fixedPrefix ? fixedPrefix.slice() : witness.slice(0,prefixLength), observed=Array(n+1).fill(0);
  if(row.length!==prefixLength) throw Error("invalid prefix length");
  const initialSums = new Set();
  for (let i=0;i<row.length;i++) {
    if (i>0 && row[i-1]>=row[i]) throw Error("unordered prefix");
    for (let j=i;j<row.length;j++) for (let k=j;k<row.length;k++) {
      const z=row[i]+row[j]+row[k];
      if (initialSums.has(z)) throw Error("prefix contains a triple collision");
      initialSums.add(z);
    }
  }
  let a=0n,b=0n,c=0n;
  for(const [i,x] of row.entries()) {
    if(x>caps[i+1]) return {n,numerator,denominator,tight,tripleSums:sums.size,prefixLength,prefixViolatesStrictCap:true};
    const h=BigInt(x);a|=1n<<h;b|=a<<h;c|=b<<h;
  }
  function lowBitIndex(bit) {
    const hex=bit.toString(16);
    return 4*(hex.length-1)+({1:0,2:1,4:2,8:3}[hex[0]]);
  }
  function visit(single,pair,triple) {
    const depth=row.length;
    observed[depth]++;
    if(depth===n) throw Error("strict competitor "+JSON.stringify(row));
    const last=row[depth-1],next=depth+1;
    if(last>=caps[next]) return;
    let twice=0n,once=0n;
    for(const y of row) twice|=triple>>BigInt(y);
    for(const y of row) once|=twice>>BigInt(y);
    let remaining=capMasks[next]&~(once|((1n<<BigInt(last+1))-1n));
    while(remaining) {
      const bit=remaining&-remaining;remaining-=bit;
      const x=lowBitIndex(bit),shift=BigInt(x);
      if((twice>>(2n*shift))&1n) continue;
      row.push(x);
      const a=single|bit,b=pair|(a<<shift);
      visit(a,b,triple|(b<<shift));
      row.pop();
    }
  }
  visit(a,b,c);
  return {n,numerator,denominator,tight,tripleSums:sums.size,prefixLength,strictFrontier:observed.slice(prefixLength),nodes:observed.reduce((x,y)=>x+y,0),strictCompletions:observed[n]};
}


// Recompute a stripe of strict suffix trees with positive sum bitsets.
// The separate winning-fiber receipt covers twelfth entry 1325.
if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const source = new URL('rank23-eleven-exact.json', import.meta.url);
  const report = JSON.parse(readFileSync(source, 'utf8'));
  const shard = Number(process.argv[2] ?? 0);
  const total = Number(process.argv[3] ?? 4);
  if (!Number.isInteger(total) || !Number.isInteger(shard) || total < 1 || shard < 0 || shard >= total) {
    throw Error('Usage: node rank23_positive_replay.mjs STRIPE NUMBER_OF_STRIPES');
  }
  function noCollision(row) {
    const sums = new Set();
    for (let i = 0; i < row.length; i++) {
      for (let j = i; j < row.length; j++) {
        for (let k = j; k < row.length; k++) {
          const sum = row[i]+row[j]+row[k];
          if (sums.has(sum)) return false;
          sums.add(sum);
        }
      }
    }
    return true;
  }
  const eligible = [];
  const [p,q] = report.price;
  for (let x = report.root.at(-1)+1; q*x < p*12**3; x++) {
    if (noCollision([...report.root,x])) eligible.push(x);
  }
  if (JSON.stringify(eligible) !== JSON.stringify(report.closedTwelfths.map(r => r.x))) {
    throw Error('The saved eligible set differs from direct triple enumeration');
  }
  const inputs = eligible.filter((x,i) => x !== 1325 && i%total===shard);
  const roots = [];
  for (const x of [...inputs].reverse()) {
    const result = verify(report.witness, 12, [...report.root,x]);
    if (result.strictCompletions !== 0 || !result.nodes) throw Error('invalid suffix traversal');
    roots.push({x,nodes:result.nodes,strictFrontier:result.strictFrontier});
  }
  console.log(JSON.stringify({target:23, price:report.price, initial11:report.root,
    witness:report.witness, shard, total, inputs, roots},null,2));
}
