// Bound the global age at which every initial left-ended prefix has settled.
// A phase phi means that the value at absolute time t is word[(t+phi)%p].
export function settlementCensus(limit, checkpoints) {
  let branches = [{left: [0], middle: [1], trailingBlack: [1], settledBy: [0]}];
  let longest = 1;
  let maxExcess = 0;
  const rows = [];

  for (let width = 2; width <= limit; width++) {
    const nextBranches = [];
    for (const {left, middle, trailingBlack, settledBy} of branches) {
      const period = middle.length;
      function extendOnce(start) {
        const word = [];
        let bit = start;
        for (let t = 0; t < period; t++) {
          word.push(bit);
          bit = left[t] ^ (middle[t] | bit);
        }
        return {word, end: bit};
      }
      const fromZero = extendOnce(0);
      const fromOne = extendOnce(1);
      const choices = [];
      if (fromZero.end === 0) choices.push(fromZero.word);
      if (fromOne.end === 1) choices.push(fromOne.word);
      if (choices.length === 0) choices.push(fromZero.word.concat(fromOne.word));

      const wait = new Int32Array(period);
      if (middle.some(Boolean)) {
        let delay = 0;
        for (let t = 2 * period - 1; t >= 0; t--) {
          delay = middle[t % period] ? 1 : delay + 1;
          if (t < period) wait[t] = delay;
        }
      }

      for (const right of choices) {
        const nextLeft = [];
        const nextTails = [];
        const nextBounds = [];
        for (let phi = 0; phi < right.length; phi++) {
          const oldPhase = phi % period;
          const bound = settledBy[oldPhase];
          const newBound = bound + wait[(bound + phi) % period];
          const tail = right[phi] ? trailingBlack[oldPhase] + 1 : 0;
          const check = left[oldPhase] ^ (middle[oldPhase] | right[phi]);
          if (right[(phi + 1) % right.length] !== check) throw Error('temporal closure');
          maxExcess = Math.max(maxExcess, 10 * newBound - 21 * width);
          longest = Math.max(longest, tail);
          nextBounds.push(newBound);
          nextTails.push(tail);
          nextLeft.push(middle[oldPhase]);
        }
        nextBranches.push({left: nextLeft, middle: right, trailingBlack: nextTails, settledBy: nextBounds});
      }
    }
    branches = nextBranches;
    if (checkpoints.has(width)) rows.push({
      width,
      orbits: branches.length,
      maxPeriod: Math.max(...branches.map(b => b.middle.length)),
      maxBlackRun: longest,
      maxSettle: Math.max(...branches.flatMap(b => b.settledBy)),
      maxPositiveExcessOverAllPreviousWidths: maxExcess,
    });
  }
  return rows;
}

// Independent whole-state exhaustive check of the phase-specific settling bounds.
function checkBounds(w){
 const n=2**(w-1),mask=2**w-1,next=new Int32Array(n),ind=new Int32Array(n);
 for(let j=0;j<n;j++){const x=2*j+1;next[j]=(((x<<2)^((x<<1)|x))&mask)>>>1;ind[next[j]]++;}
 let queue=[];for(let j=0;j<n;j++)if(!ind[j])queue.push(j);
 for(let t=0;t<queue.length;t++)if(!--ind[next[queue[t]]])queue.push(next[queue[t]]);
 let cycles=[];const classID=new Int32Array(n),phase=new Int32Array(n),dist=new Int32Array(n);
 for(let j=0;j<n;j++)if(ind[j]){let cyc=[],v=j;while(ind[v]){ind[v]=0;phase[v]=cyc.length;classID[v]=cycles.length;cyc.push(2*v+1);v=next[v];}cycles.push(cyc);}
 for(let t=queue.length-1;t>=0;t--){const j=queue[t],v=next[j];classID[j]=classID[v];const p=cycles[classID[j]].length;phase[j]=(phase[v]+p-1)%p;dist[j]=dist[v]+1;}
 let slack=0,maxTransient=0;
 for(let j=0;j<n;j++){const cyc=cycles[classID[j]],t0=phase[j];let settle=0;
   for(let col=1;col<w;col++){const driver=1<<(col-1);if(cyc.some(v=>(v&driver)!==0)){let time=settle;
       while(!(cyc[(time+t0)%cyc.length]&driver))time++;settle=time+1;}}
   if(dist[j]>settle)throw Error('settlement bound');slack=Math.max(slack,settle-dist[j]);maxTransient=Math.max(maxTransient,dist[j]);
 }return {width:w,phaseStatesChecked:n,trueMaxTransient:maxTransient,largestSlack:slack};
}
const widths = new Set([8,16,32,64,256,1024,4096,16384,65536,262144,1000000]);
const large = settlementCensus(1000000, widths);
const independent = Array.from({length:18}, (_,i) => checkBounds(i+2));
if (large.some(row => row.maxPositiveExcessOverAllPreviousWidths)) throw Error('21/10 bound failed');
console.log(JSON.stringify({large, independent}, null, 2));
