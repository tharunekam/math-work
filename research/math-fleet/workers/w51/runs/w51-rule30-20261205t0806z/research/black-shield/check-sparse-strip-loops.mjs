import {readFile} from 'node:fs/promises';
const receipt=JSON.parse(await readFile(new URL('sparse-strip-loops.json',import.meta.url),'utf8'));
for (const tape of receipt.traces) {
  let row=tape.initial;
  const observed=[];
  for (let t=0;t<tape.period;t++) {
    const center=Number(tape.center[t%tape.center_period]);
    const exterior=Number(tape.exterior[t]);
    const bits=Array.from({length:tape.width},(_,i)=>(row>>>i)&1);
    observed.push(bits[0]);
    row=bits.reduce((next,current,j)=>{
      const left=j===0?center:bits[j-1];
      const right=j+1===tape.width?exterior:bits[j+1];
      return next|((left^(current|right))<<j);
    },0);
  }
  if (row!==tape.initial || tape.period%tape.center_period!==0) throw Error('Strip did not close');
  const discrepancies=[];
  for(let t=0;t<tape.period;t++) if(tape.center[t%tape.center_period]==='0' && observed[t]!==observed[(t+tape.center_period)%tape.period]) discrepancies.push(t);
  if(JSON.stringify(discrepancies)!==JSON.stringify(tape.white_phase_disagreements)) throw Error('Incorrect readout times');
}
console.log(JSON.stringify({cycles:receipt.traces.length,checked_site_updates:receipt.independent_bit_updates}));
