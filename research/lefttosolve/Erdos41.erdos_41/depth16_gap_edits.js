"use strict";

// Zero is the first value. Every later choice either preserves the reference
// gap or consumes one edit. Candidates must satisfy the strict cubic deadline.
function gapSearch(ref,p,q,budget,maxResults=1) {
  const n=ref.length,cap=Array.from({length:n},(_,i)=>Math.floor((p*(i+1)**3-1)/q));
  if(ref[0]!==0||n<2||n>24||ref.some((v,i)=>!Number.isSafeInteger(v)||(i>0&&v<=ref[i-1])))throw Error('invalid increasing reference');
  const words=((3*cap[n-1])>>>5)+2;
  const triples=Array.from({length:n+1},()=>new Uint32Array(words));
  const pairs=Array.from({length:n+1},()=>new Int32Array(n*(n+1)/2));
  const row=new Int32Array(n);triples[1][0]=1;
  const nodes=new Float64Array(n+1),attempts=new Float64Array(n+1),leaves=new Float64Array(budget+1),witnesses=[];
  function accept(k,x) {
    attempts[k+1]++;const t=triples[k],ps=pairs[k],count=k*(k+1)/2;
    for(let j=0;j<count;j++){const s=x+ps[j];if((t[s>>>5]>>>(s&31))&1)return false;}
    for(let j=0;j<k;j++){const s=2*x+row[j];if((t[s>>>5]>>>(s&31))&1)return false;}
    const s=3*x;if((t[s>>>5]>>>(s&31))&1)return false;
    const next=triples[k+1],np=pairs[k+1];next.set(t);np.set(ps.subarray(0,count));
    for(let j=0;j<count;j++){const a=x+ps[j];next[a>>>5]|=1<<(a&31);}
    for(let j=0;j<k;j++){const a=2*x+row[j];next[a>>>5]|=1<<(a&31);np[count+j]=x+row[j];}
    next[s>>>5]|=1<<(s&31);np[count+k]=2*x;row[k]=x;return true;
  }
  function dfs(k,used) {
    nodes[k]++;if(k===n){leaves[used]++;if(witnesses.length<maxResults)witnesses.push(Array.from(row));return maxResults>0&&witnesses.length>=maxResults;}
    const last=row[k-1],x0=last+ref[k]-ref[k-1];
    if(x0<=cap[k]&&accept(k,x0)&&dfs(k+1,used))return true;
    if(used===budget)return false;
    for(let x=last+1;x<=cap[k];x++){
      if(x!==x0&&accept(k,x)&&dfs(k+1,used+1))return true;
    }return false;
  }
  const started=Date.now();dfs(1,0);
  return {ref,p,q,budget,maxResults,nodes:Array.from(nodes),attempts:Array.from(attempts),leaves:Array.from(leaves),witnesses,seconds:(Date.now()-started)/1000};
}

const references = [[0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714],[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074,2797]];
const fixtures = [{"ref":[0,2,6,12],"p":1,"q":2,"budget":2,"counts":[0,4,128]},{"ref":[0,1,5,12,30],"p":1,"q":3,"budget":2,"counts":[0,9,25]},{"ref":[0,2,5,14,35],"p":1,"q":2,"budget":2,"counts":[0,29,348]},{"ref":[0,3,6,15,23],"p":1,"q":3,"budget":2,"counts":[0,0,10]},{"ref":[0,6,18,35,54],"p":1,"q":2,"budget":2,"counts":[0,1,22]}];

if (typeof require !== "undefined" && require.main === module) {
  const args = process.argv.slice(2);
  if (args[0] === "fixtures") {
    for (const test of fixtures) {
      const result = gapSearch(test.ref, test.p, test.q, test.budget, 0);
      if (String(result.leaves) !== String(test.counts)) {
        throw Error("fixture changed: " + JSON.stringify(test));
      }
    }
    console.log(JSON.stringify(fixtures, null, 2));
  } else {
    const center = args[0] === "incumbent" ? 0 : args[0] === "optimum15" ? 1 : -1;
    const budget = Number(args[1]);
    if (center < 0 || !Number.isInteger(budget) || budget < 0 || budget > 15) {
      throw Error("usage: node depth16_gap_edits.js fixtures | {incumbent,optimum15} BUDGET");
    }
    console.log(JSON.stringify(gapSearch(references[center], 395, 576, budget), null, 2));
  }
}
