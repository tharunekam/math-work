/** Conditional endpoint law for every negative-input prefix, Rule 30.
 *  Usage: node check-predictable.mjs [largest horizon through 10].
 *  The pointwise recurrence is checked independently at every intermediate row.
 */
function verify(N) {
  if (!Number.isInteger(N) || N < 1 || N > 10) throw Error("choose 1 <= N <= 10");
  const origin = 2 * N - 1, seeds = 2 ** origin, mask = 2 ** (3*N) - 1;
  const law = (row) => ((row << 1) ^ (row | (row >>> 1))) & mask;
  const bit = (row,j) => (row >>> (origin+j)) & 1;
  const positive = (row,t) => {
    for (let j=1;j<=t;j++) if (bit(row,j)) return j;
    throw Error("positive front missing");
  };
  const pasts = new Map(), endpointHistogram = Array(N+1).fill(0);
  let samples = 0, largestW = 0, largestD = 0;
  for (let left=0;left<seeds;left++) {
    let row=seeds+left, past=0, white=0, capWeight=0;
    for (let t=0;t<N;t++) {
      const w=1-bit(row,0), next=law(row);
      past=2*past+w;
      white+=w;
      for(let h=1;h<=t+1;h++){
        let ok=bit(row,h-1)||bit(row,h);
        for(let j=-h;j<=h-2;j++)ok=ok&&bit(row,j);
        if(!ok)break;
        capWeight++;
      }
      if (t>0) {
        const D=positive(row,t), E=positive(next,t+1);
        let L=0;while(L<=t && bit(row,L))L++;
        const R=L+bit(row,L+1), p=j=>1-2**(-j);
        if((R>0)!==(w===0||D===1))throw Error("right reset test");
        if(E!==(R||D-1))throw Error("right distance recurrence");
        if((2*w-1)*p(D)!==w+p(E)-p(D)-p(R))throw Error("predictable balance");
        samples++;
      }
      row=next;
    }
    let d=0;while(d<=N&&!bit(row,-d)&&!bit(row,d))d++;
    const D=positive(row,N);
    if(capWeight!==white+d)throw Error("spatial endpoint identity");
    if(!pasts.has(past))pasts.set(past,{D,white,tail:Array(N+1).fill(0)});
    const h=pasts.get(past);
    if(D!==h.D||white!==h.white)throw Error("right distance not predictable");
    largestW=Math.max(largestW,white);largestD=Math.max(largestD,D);
    for(let j=0;j<=d;j++)h.tail[j]++;
    endpointHistogram[d]++;
  }
  if (pasts.size!==2**(N-1))throw Error("missing center prefixes");
  const completions=2**N;
  for(const {D,tail} of pasts.values())for(let h=0;h<=N;h++)
    if(tail[h]!==(h<=D?completions/2**h:0))throw Error("conditional endpoint law");
  return {N,seeds,centerPrefixes:pasts.size,completionsPerPrefix:completions,
    checkedPositiveDistanceSteps:samples,largestWhiteCount:largestW,largestPositiveDistance:largestD,
    endpointHistogram};
}

const limit=Number(process.argv[2]||10);
console.log(JSON.stringify(Array.from({length:limit},(_,i)=>verify(i+1)),null,2));
