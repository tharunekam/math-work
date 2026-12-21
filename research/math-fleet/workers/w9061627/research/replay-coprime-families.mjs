// Independently compare the complete unit-fraction test and the coprime divisor families.
const limit = 1600;
const factors = Array.from({length:limit+1},()=>[]);
for (let d=1; d<=limit; d++) for (let n=d; n<=limit; n+=d) factors[n].push(d);
function gcd(u,v) { while(v) [u,v] = [v,u%v]; return u; }
let fixedPairs=0, solutions=0, testedY=0, simpleOnly=0, shiftedOnly=0, both=0, primes=0;
for (let p=7; p<=limit; p++) {
  if (factors[p].length!==2) continue;
  primes++;
  for (let x=Math.floor(p/5)+1; 5*x<=3*p; x++) {
    const r=5*x-p, D=p*x;
    let decomposes=false;
    for (let y=Math.floor(D/r)+1; r*y<=2*D; y++) {
      testedY++;
      if ((D*y)%(r*y-D)===0) { decomposes=true; break; }
    }
    let simple=false, shifted=false;
    for (const a of factors[x]) for (const b of factors[x/a]) {
      if (gcd(a,b)!==1) continue;
      const h=x/(a*b);
      simple ||= (a+b)%r===0;
      shifted ||= (1+5*b*b*h)%r===0;
    }
    if(decomposes!==(simple||shifted)) throw Error('Disagreement at p='+p+', x='+x);
    fixedPairs++;
    solutions+=Number(decomposes);
    simpleOnly+=Number(simple&&!shifted); shiftedOnly+=Number(shifted&&!simple);
    both+=Number(simple&&shifted);
  }
}
console.log(JSON.stringify({limit,primes,fixedPairs,solutions,testedY,simpleOnly,shiftedOnly,both},null,2));
