// Run with Node.js 20 or later. Both roots are independent full strict suffix replays.
function verify(witness, prefixLength) {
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
  const row=witness.slice(0,prefixLength), observed=Array(n+1).fill(0);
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
const cases=[{"row":[0,6,14,23,47,68,120,252,324,540,725,1340,1757,2564,3141,4765,5560,6591,7529,8427,10476,11314],"depth":13},{"row":[0,6,14,23,47,68,120,252,324,540,725,1651,2517,2994,3801,4752,5714,6678,8010,9338,10821,11978],"depth":12}];
console.log(JSON.stringify(cases.map(({row,depth})=>verify(row,depth)),null,2));
