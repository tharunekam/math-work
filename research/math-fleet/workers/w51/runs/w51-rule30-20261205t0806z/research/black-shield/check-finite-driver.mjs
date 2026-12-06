import { readFileSync } from "node:fs";

async function checkFiniteDrivers(commonSource) {
  const word = BigInt(commonSource.match(/def word : Nat := (\d+)/)[1]);
  const initialOne = BigInt(commonSource.match(/def initial \(b : Bool\) : Nat := if b then (\d+) else 0/)[1]);
  const cases = [[51,51],[51,128],[51,512],[52,256],[64,256],[127,512],[512,512]];
  let integerCellComparisons = 0;
  let centerComparisons = 0;
  const records = [];
  for (const [period, horizon] of cases) {
    const radius = horizon + 1;
    const driver = time => Number((word >> BigInt(time % period)) & 1n);
    const centers = [];
    const eastern = [];
    const seeds = [];
    for (const initial of [0n, initialOne]) {
      let row = initial;
      let older = Array.from({length:radius+2},(_,time)=>driver(time));
      let previous = [];
      for (let time=0;time<=radius;time++) {
        previous.push(driver(time+1) ^ (driver(time) | Number(row & 1n)));
        row = (2n * row + BigInt(driver(time))) ^ (row | (row / 2n));
      }
      const western = [driver(0),previous[0]];
      for (let distance=2;distance<=radius;distance++) {
        const next = [];
        for (let time=0;time<previous.length-1;time++) {
          next.push(previous[time+1] ^ (previous[time] | older[time]));
        }
        western.push(next[0]);
        older = previous;
        previous = next;
      }
      let cells = [];
      let packed = 0n;
      for (let position=-radius;position<=radius;position++) {
        const bit = position<0 ? western[-position] :
          position===0 ? driver(0) : Number((initial >> BigInt(position-1)) & 1n);
        cells.push(bit);
        if (bit) packed |= 1n << BigInt(position+radius);
      }
      seeds.push("0x"+packed.toString(16));
      const centerTrace = [];
      const easternTrace = [];
      for (let time=0;time<=horizon;time++) {
        for (let index=0;index<cells.length;index++) {
          if (Number((packed >> BigInt(index)) & 1n)!==cells[index]) {
            throw Error("Independent full-row updates disagreed");
          }
          integerCellComparisons++;
        }
        const center = Number((packed >> BigInt(radius+time)) & 1n);
        const east = Number((packed >> BigInt(radius+time+1)) & 1n);
        if (center!==driver(time)) throw Error("Prescribed prefix was not preserved");
        centerComparisons++;
        centerTrace.push(center);
        easternTrace.push(east);
        const next = [];
        for (let index=0;index<cells.length+2;index++) {
          const left = cells[index-2] ?? 0;
          const middle = cells[index-1] ?? 0;
          const right = cells[index] ?? 0;
          next.push(left ^ (middle | right));
        }
        cells = next;
        packed = (packed << 2n) ^ ((packed << 1n) | packed);
      }
      centers.push(centerTrace);
      eastern.push(easternTrace);
    }
    for (let time=0;time<=horizon;time++) {
      if (centers[0][time]!==centers[1][time]) throw Error("Center prefixes differ");
      if (time+period<=horizon && centers[0][time+period]!==centers[0][time]) {
        throw Error("Finite clock relation failed");
      }
    }
    if (!centers[0].slice(0,35).every(x=>x===1) || centers[0][35]!==0) {
      throw Error("Black run endpoint failed");
    }
    for (let time=35;time<51;time++) {
      if (eastern[0][time]!==eastern[1][time]) throw Error("Eastern agreement failed");
    }
    if (eastern[0][51]===eastern[1][51]) throw Error("Sharp mismatch failed");
    records.push({period,horizon,radius,seeds,eastern_at_51:[eastern[0][51],eastern[1][51]]});
    await new Promise(resolve=>setTimeout(resolve,0));
  }
  return {records,integer_cell_comparisons:integerCellComparisons,
    center_comparisons:centerComparisons,all_passed:true,
    scope:"Finite-support initial configurations with prescribed periodic center prefixes through H.",
    kernel_verified:false,root_proved:false};
}
const source=readFileSync(process.argv[2],"utf8");
console.log(JSON.stringify(await checkFiniteDrivers(source),null,2));
