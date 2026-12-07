function shortAudit(table) {
 const rows=[];for(let q=0;q<16;q++){const entries=[];for(let x=0;x<7;x++)for(let s=0;s<4;s++)if([0,1,2,3].every(t=>+table[x][(t+s)%4]===(q>>t&1)))entries.push([x,s]);let found;for(const [x,s] of entries)for(const [y,v] of entries)for(let t=0;t<4;t++)if(!table[x][(t+s)%4]&&table[(x+1)%7][(t+s)%4]!==table[(y+1)%7][(t+v)%4])found??=[q,x,s,y,v,t];if(found)rows.push(found)}
 let phases=0;for(let x=0;x<7;x++)for(let t=0;t<4;t++){if(+table[x][(t+1)%4]!==((+table[(x+6)%7][t])^((+table[x][t])|(+table[(x+1)%7][t]))))throw Error("ether rule");phases++}
 const obstructed=new Set(rows.map(r=>r[0]));let tests2=0,tests4=0;
 for(let K=1;K<=9;K++){const n=2**K,bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(n))-1n,even=full/3n,cache=[new Map(),new Map()];const succ=[0,1].map(b=>bit.map((_,i)=>{const a=(((i<<1)|b)^(i|(i>>1)))&(n-1),z=(((i<<1)|b)^(i|(i>>1)|(1<<(K-1))))&(n-1);return bit[a]|bit[z]}));function image(A,b){if(!cache[b].has(A)){let B=0n;for(let i=0;i<n;i++)if(A&bit[i])B|=succ[b][i];cache[b].set(A,B)}return cache[b].get(A)}
 for(const len of [2,4])for(let q=0;q<2**len;q++){if(len===4&&!obstructed.has(q))continue;for(let r=1;r<=5;r++){let A=full;for(let m=0;m<=8;m++){let B=A,ok=true;for(let i=0;i<len*r;i++){const b=q>>(i%len)&1;if(!b&&(B&even)&&(B&(full^even)))ok=false;B=image(B,b)}if((B&A)!==B||ok!==(len===2&&q===3))throw Error("counterexample "+[len,q,r,K,m]);if(len===2)tests2++;else tests4++;A=B}}}}
 return{period_four_ether_updates:phases,collisions:rows,widths:[1,9],warmups:[0,8],period_multipliers:[1,5],two_letter_full_strip_tests:tests2,four_letter_obstruction_strip_tests:tests4}
}
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
const source=readFileSync(process.argv[2],'utf8');
if(createHash('sha256').update(source).digest('hex')!=='9413bfbf7b8d53f8320160d28b1c8ec7644a12369bcc224be9405415c27e282d')throw Error('unexpected sponsor ether source');
const table=JSON.parse(source.split('def etherTable : List (List Bool) :=')[1].split('/--')[0].trim());
function combAudit(table, maximum = 128) {
  const modes = [0, 1, 2, 3];
  let fronts = 0, comparisons = 0, transitions = 0;
  for (let q = 0; q <= maximum; q++) {
    const N = 7 * (q + 1), origin = N + 2, top = N + 40, size = origin + top + 1;
    const low = BigInt(origin), all = (1n << BigInt(size)) - 1n;
    const ether = Array(4).fill(0n);
    for (let x = -origin; x <= top; x++) {
      const j = ((x + 2) % 7 + 7) % 7;
      for (let t = 0; t < 4; t++) {
        if (table[j][t]) ether[t] |= 1n << BigInt(x + origin);
      }
    }
    for (const mode of modes) {
      let orbit = 0n;
      for (let j = 0; j <= q; j++) orbit |= 1n << BigInt(origin - 7 * j);
      for (let x = 22; x <= top; x++) {
        const b = mode === 1 || (mode === 2 && (x & 1)) ||
          (mode === 3 && ((Math.imul(x + 11, 2654435761) >>> ((x + 3*q) % 27)) & 1));
        if (b) orbit |= 1n << BigInt(x + origin);
      }
      for (let t = 0; t <= N; t++) {
        const edge = -N + t, right = edge + 1;
        const interval = ((1n << BigInt(-edge)) - 1n) << BigInt(origin + right);
        const difference = orbit ^ ether[t % 4];
        if ((difference & interval) !== 0n || (difference >> BigInt(origin + edge) & 1n) === 0n) {
          throw new Error("Wrong exact comb departure: " + [q, mode, t]);
        }
        comparisons += -edge + 1;
        fronts++;
        if (t === 7*q + 1 && ((orbit >> (low-6n)) & 1n) === BigInt(t % 2)) {
          throw new Error("Alternating observation did not depart on time");
        }
        if (t < N) {
          orbit = ((orbit << 1n) ^ (orbit | (orbit >> 1n))) & all;
          transitions++;
        }
      }
    }
  }
  return {western_particles: [0, maximum], right_tails: modes.length,
    first_discrepancies: fronts, physical_cell_comparisons: comparisons, spacetime_updates: transitions,
    earliest_omitted_spike: "-7*(q+1)", observed_column: -6, alternating_bits: "7*q+1"};
}

function singleEasternSeedStrip(table) {
  const width = 23, mask = (1 << width) - 1;
  let states = [32];
  const seen = new Map(), sizes = [];
  for (let t = 0; t < 120; t++) {
    const phase = t % 4, wall = phase % 2;
    for (const state of states) {
      if (wall === 0 && (state & 1) !== Number(table[4][phase])) {
        throw new Error("The physical right bit departed at a white wall");
      }
    }
    const key = phase + "/" + states.join(",");
    if (seen.has(key)) {
      return {width, initial_mask: 32, entry: seen.get(key), period: t-seen.get(key),
        largest_reachable_set: Math.max(...sizes), states_per_tick: sizes};
    }
    seen.set(key,t);
    sizes.push(states.length);
    const next = new Set();
    for (const state of states) {
      for (const exterior of [0,1]) {
        next.add((((state << 1) | wall) ^ (state | (state >> 1) | (exterior << (width-1)))) & mask);
      }
    }
    states = Array.from(next).sort((x,y) => x-y);
  }
  throw new Error("No repeated strip state set");
}

console.log(JSON.stringify({...shortAudit(table),comb:combAudit(table),strip:singleEasternSeedStrip(table)},null,2));
