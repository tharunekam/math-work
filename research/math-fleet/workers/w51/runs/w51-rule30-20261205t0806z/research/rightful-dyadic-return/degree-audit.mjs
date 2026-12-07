// Recover the Newton coefficients from actual time traces by the binary
// subset transform. The largest nonzero coefficient is the difference degree.
function degree(trace) {
  const values=Uint8Array.from(trace);
  for(let bit=1; bit<values.length; bit*=2) {
    for(let block=0; block<values.length; block+=2*bit) {
      for(let t=0; t<bit; t++) values[block+bit+t]^=values[block+t];
    }
  }
  for(let i=values.length-1; i>=0; i--) if(values[i]) return i;
  return 0;
}

function word(bits, period, length) {
  return Uint8Array.from({length},(_,i)=>(bits>>>(i%period))&1);
}

let checked=0, prefixes=0, degrees=0, physical=0;
let random=0x6fa911cd;
function next() { random=(Math.imul(random,1664525)+1013904223)>>>0;return random; }
for(const P of [2,4,8,16]) {
  const exhaustive=P<=4;
  const drives=exhaustive?2**(2*P):64;
  for(let samples=0; samples<drives; samples++) {
    const source=exhaustive?samples:next();
    const length=P*2**Math.min(P,9);
    let a=word(source,P,length), b=word(source>>>P,P,length);
    const seed=next();
    for(let lane=1; lane<=2*Math.min(P-1,8)+1; lane++) {
      const s=new Uint8Array(length);
      let x=(seed>>>(lane-1))&1;
      for(let t=0; t<length; t++) { s[t]=x; x^=a[t]|b[t]; }
      if(x!==s[0]) throw Error("Incomplete periodic orbit");
      const k=Math.floor(lane/2);
      const bound=lane%2 ? (2**(k+1)-1)*P+k : 2**k*P;
      if(degree(s)>bound) throw Error("Difference degree bound");
      degrees++;
      if(lane%2) {
        const clock=2**(k+1)*P;
        for(let t=0;t<length;t++) {
          if(s[t]!==s[(t+clock)%length] || b[t]!==b[(t+clock)%length]) throw Error("Paired clock");
          checked+=2;
        }
        prefixes++;
      }
      physical+=length;
      a=b;b=s;
    }
  }
}
let T=1;
const caps=[T];
for(let i=0;i<3;i++){T+=2**T;caps.push(T);}
console.log(JSON.stringify({external_dyadic_periods:[2,4,8,16],exhaustive_periods:[2,4],
  degree_inequalities:degrees,physically_advanced_cells:physical,
  terminal_pairs:prefixes,individual_clock_comparisons:checked,adaptive_capacities:caps},null,2));
