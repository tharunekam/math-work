function replay() {
  let rng = 0x31b9e72;
  function bits() {
    rng ^= rng << 13;
    rng ^= rng >>> 17;
    rng ^= rng << 5;
    return rng >>> 0;
  }
  const cases = [];
  let ticks = 0, comparisons = 0;
  for (const odd of [1,3,5,7,9]) for (const r of [0,1,2,3]) {
    const dyadic = 2**r, inputPeriod = odd*dyadic;
    for (let k = 0; k < Math.min(4,dyadic); k++) {
      const width = 2*k+1, clock = inputPeriod*2**(k+1), mask = 2**width-1;
      let tapes = 0, words = 0;
      for (let experiment = 0; experiment < 4; experiment++) {
        const feed = Array.from({length:inputPeriod}, () => bits()%4);
        // Include an exact tape with uncontracted odd input period.
        if (experiment === 0) for (let i=0;i<inputPeriod;i++) feed[i]=(i===0?3:0);
        tapes++;
        const starts = width <= 5 ? Array.from({length:2**width},(_,i)=>i)
                                   : Array.from({length:8},()=>bits()&mask);
        for (const initial of starts) {
          let x=initial;
          let cells=Array.from({length:width},(_,j)=>Math.floor(x/2**j)%2);
          const phase=bits()%inputPeriod;
          for(let t=0;t<clock;t++) {
            const low=feed[(t+phase)%inputPeriod];
            const row=x*4+low;
            x=(x^((row>>1)|row))&mask;
            const physical=[low&1,low>>1,...cells];
            cells=cells.map((bit,j)=>bit^(physical[j+1]|physical[j]));
            const direct=cells.reduce((a,v,j)=>a+v*2**j,0);
            if (x!==direct) throw Error("Packed and sitewise Rule 30 disagree");
            comparisons+=width;
            ticks++;
          }
          if (x!==initial) throw Error("Uniform driven period failed");
          words++;
        }
      }
      cases.push({odd,r,k,width,inputPeriod,clock,tapes,words});
    }
  }
  return {seed:0x31b9e72,cases,ticks,physical_bit_comparisons:comparisons};
}
console.log(JSON.stringify(replay(),null,2));
