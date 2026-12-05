"use strict";

// Zero is the first value. Every later choice either preserves the reference
// gap or consumes one edit. Candidates must satisfy the strict cubic deadline.
function gapSearchPartition(ref,p,q,budget,maxResults=1) {
  const n=ref.length,cap=Array.from({length:n},(_,i)=>Math.floor((p*(i+1)**3-1)/q));
  if(ref[0]!==0||n<2||n>24||ref.some((v,i)=>!Number.isSafeInteger(v)||(i>0&&v<=ref[i-1])))throw Error('invalid increasing reference');
  const words=((3*cap[n-1])>>>5)+2;
  const triples=Array.from({length:n+1},()=>new Uint32Array(words));
  const pairs=Array.from({length:n+1},()=>new Int32Array(n*(n+1)/2));
  const row=new Int32Array(n);triples[1][0]=1;
  const block=Array.from({length:n+1},()=>new Uint32Array((cap[n-1]>>>5)+2));
  const nodes=new Float64Array(n+1),attempts=new Float64Array(n+1),leaves=new Float64Array(budget+1),witnesses=[];
  function accept(k,x,oneCleared=false) {
    if(!oneCleared)attempts[k+1]++;const t=triples[k],ps=pairs[k],count=k*(k+1)/2;
    if(!oneCleared) for(let j=0;j<count;j++){const s=x+ps[j];if((t[s>>>5]>>>(s&31))&1)return false;}
    for(let j=0;j<k;j++){const s=2*x+row[j];if((t[s>>>5]>>>(s&31))&1)return false;}
    const s=3*x;if((t[s>>>5]>>>(s&31))&1)return false;
    const next=triples[k+1],np=pairs[k+1];next.set(t);np.set(ps.subarray(0,count));
    for(let j=0;j<count;j++){const a=x+ps[j];next[a>>>5]|=1<<(a&31);}
    for(let j=0;j<k;j++){const a=2*x+row[j];next[a>>>5]|=1<<(a&31);np[count+j]=x+row[j];}
    next[s>>>5]|=1<<(s&31);np[count+k]=2*x;row[k]=x;return true;
  }
  const stamped=new Int32Array(4*cap[n-1]+3*ref[n-1]+8);
  let epoch=0,impossibleBlocks=0;
  const suffix=Array.from({length:n},(_,k)=>{
    const offsets=ref.slice(k).map(x=>x-ref[k]), two=[],three=new Set();
    let valid=true,hi=Infinity;
    for(let i=0;i<offsets.length;i++){
      hi=Math.min(hi,cap[k+i]-offsets[i]);
      for(let j=i;j<offsets.length;j++){
        two.push(offsets[i]+offsets[j]);
        for(let l=j;l<offsets.length;l++){
          const x=offsets[i]+offsets[j]+offsets[l];if(three.has(x))valid=false;three.add(x);
        }
      }
    }
    return {offsets,two,valid,hi};
  });
  const segments=Array.from({length:n},(_,i)=>Array.from({length:n+1},(_,end)=>{
    if(end<=i)return null;
    const offsets=ref.slice(i,end).map(x=>x-ref[i]),two=[],ts=new Set();let valid=true;
    for(let a=0;a<offsets.length;a++)for(let b=a;b<offsets.length;b++){
      two.push(offsets[a]+offsets[b]);for(let c=b;c<offsets.length;c++){let u=offsets[a]+offsets[b]+offsets[c];if(ts.has(u))valid=false;ts.add(u);}
    }
    return {offsets,two,valid};
  }));
  let impossiblePartitions=0;
  function segmentValid(k,from,end){
    if(end===from+1)return true;
    const v=segments[from][end];if(!v.valid)return false;
    if(epoch>2000000000){stamped.fill(0);epoch=0;}
    let token=++epoch;const ps=pairs[k],np=k*(k+1)/2;
    for(const d of v.offsets)for(let j=0;j<np;j++){const z=d+ps[j];if(stamped[z]===token)return false;stamped[z]=token;}
    token=++epoch;
    for(const d of v.two)for(let j=0;j<k;j++){const z=d+row[j];if(stamped[z]===token)return false;stamped[z]=token;}
    return true;
  }
  function canPartition(k,limit){
    let start=k;
    for(let kLeft=limit;kLeft>0;kLeft--){
      if(n-start<=kLeft || segmentValid(k,start,n))return true;
      if(kLeft===1)return false;
      let lo=start+1,hi=n;
      while(lo+1<hi){let mid=(lo+hi)>>>1;if(segmentValid(k,start,mid))lo=mid;else hi=mid;}
      start=lo;
    }
    return false;
  }
  function dfs(k,used) {
    nodes[k]++;if(k===n){leaves[used]++;if(witnesses.length<maxResults)witnesses.push(Array.from(row));return maxResults>0&&witnesses.length>=maxResults;}
    const last=row[k-1],x0=last+ref[k]-ref[k-1];
    if(x0<=cap[k]&&accept(k,x0)&&dfs(k+1,used))return true;
    if(used===budget)return false;
    const finalEdit=used+1===budget;
    if(budget-used<=4&&!canPartition(k,budget-used)){
      if(finalEdit)impossibleBlocks++;else impossiblePartitions++;return false;
    }
    const lo=last+1,hi=finalEdit?suffix[k].hi:cap[k];
    if(hi<lo)return false;
    const fw=lo>>>5,lw=hi>>>5,b=block[k],t=triples[k],top=3*last,pairsK=pairs[k],count=k*(k+1)/2;
    attempts[k+1]+=Math.max(0,hi-lo+1)-(x0<=hi?1:0);
    b.fill(0,fw,lw+1);
    for(let j=0;j<count;j++){
      const v=pairsK[j],off=v>>>5,sh=v&31,end=Math.min(lw,(top-v)>>>5);
      if(sh){for(let w=fw;w<=end;w++) b[w]|=(t[w+off]>>>sh)|(t[w+off+1]<<(32-sh));}
      else{for(let w=fw;w<=end;w++)b[w]|=t[w+off];}
    }
    if(x0<=hi)b[x0>>>5]|=1<<(x0&31);
    for(let w=fw;w<=lw;w++){
      let avail=(~b[w])>>>0;
      if(w===fw)avail=(avail&(-1<<(lo&31)))>>>0;
      if(w===lw&&(hi&31)!==31)avail=(avail&((1<<((hi&31)+1))-1))>>>0;
      while(avail){
        const x=32*w+31-Math.clz32(avail&-avail);avail=(avail&(avail-1))>>>0;
        if(accept(k,x,true)&&dfs(k+1,used+1))return true;
      }
    }return false;
  }
  const started=Date.now();dfs(1,0);
  return {ref,p,q,budget,maxResults,impossibleBlocks,impossiblePartitions,nodes:Array.from(nodes),attempts:Array.from(attempts),leaves:Array.from(leaves),witnesses,seconds:(Date.now()-started)/1000};
}

const references = [[0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714],[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074,2797]];
const fixtures = [{"ref":[0,2,6,12],"p":1,"q":2,"budget":2,"counts":[0,4,128]},{"ref":[0,1,5,12,30],"p":1,"q":3,"budget":2,"counts":[0,9,25]},{"ref":[0,2,5,14,35],"p":1,"q":2,"budget":2,"counts":[0,29,348]},{"ref":[0,3,6,15,23],"p":1,"q":3,"budget":2,"counts":[0,0,10]},{"ref":[0,6,18,35,54],"p":1,"q":2,"budget":2,"counts":[0,1,22]}];

if (typeof require !== "undefined" && require.main === module) {
  const args = process.argv.slice(2);
  if (args[0] === "fixtures") {
    for (const test of fixtures) {
      const result = gapSearchPartition(test.ref, test.p, test.q, test.budget, 0);
      if (String(result.leaves) !== String(test.counts)) {
        throw Error("fixture changed: " + JSON.stringify(test));
      }
    }
    console.log(JSON.stringify(fixtures, null, 2));
  } else {
    const center = args[0] === "incumbent" ? 0 : args[0] === "optimum15" ? 1 : -1;
    const budget = Number(args[1]);
    if (center < 0 || !Number.isInteger(budget) || budget < 0 || budget > 15) {
      throw Error("usage: node depth16_gap_partition_edits.js fixtures | {incumbent,optimum15} BUDGET");
    }
    console.log(JSON.stringify(gapSearchPartition(references[center], 395, 576, budget), null, 2));
  }
}
