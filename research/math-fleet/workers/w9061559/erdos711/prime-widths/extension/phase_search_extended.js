'use strict';
const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
function pop(mask){let n=0;while(mask){mask&=(mask-1n);n++;}return n;}
function check(P,W){
  let nodes=0,subsets=0;
  const phases=P.map(p=>Array.from({length:p},(_,r)=>{let mask=0n;for(let y=r;y<W;y+=p)mask|=1n<<BigInt(y);return {p,r,mask,count:pop(mask)};}).sort((a,b)=>a.count-b.count));
  for(let s=1;s<=P.length;s++){
    const budget=s-1, valid=P.map((p,i)=>Math.floor(W/p)<=budget?i:-1).filter(i=>i>=0);
    if(valid.length<s)continue;
    function choose(first,rows){
      if(rows.length<s){
        for(let i=first;i<=valid.length-(s-rows.length);i++){
          const witness=choose(i+1,rows.concat(valid[i]));if(witness)return witness;
        }return null;
      }
      subsets++;
      function phaseSearch(j,used,choices){
        nodes++;
        if(j===rows.length)return choices;
        for(const ph of phases[rows[j]]){
          const union=used|ph.mask;
          if(pop(union)>budget)continue;
          const result=phaseSearch(j+1,union,choices.concat({p:ph.p,r:ph.r}));
          if(result)return result;
        }return null;
      }
      return phaseSearch(0,0n,[]);
    }
    const witness=choose(0,[]);
    if(witness)return {ok:false,witness,nodes,subsets};
  }
  return {ok:true,nodes,subsets};
}
function solve(cutoffs) {
  const out=[];
  let old=0;
  for(const n of cutoffs){
    const P=primes.filter(p=>p<=n);
    let low=Math.max(old,n)-1,high=Math.max(2*n,low+1);
    while(!check(P,high).ok) {low=high;high=2*high;}
    while(high-low>1){const mid=Math.floor((high+low)/2);if(check(P,mid).ok)high=mid;else low=mid;}
    const bad=check(P,high-1),good=check(P,high);
    if(bad.ok||!good.ok)throw Error('boundary');
    out.push({n,h:high,lower:bad.witness,upperNodes:good.nodes,upperFamilyCount:good.subsets});
    old=high;
  }
  return out;
}

if (process.argv.length === 2) {
  console.log(JSON.stringify(solve([61,67,71,73,79]),null,2));
} else {
  const [flag, cutoff, width] = process.argv.slice(2);
  const n = Number(cutoff), w = Number(width);
  if (flag !== "--check-width" || process.argv.length !== 5 ||
      !Number.isInteger(n) || n < 2 || n > 97 || !Number.isInteger(w) || w < 1)
    throw Error("Usage: node phase_search_extended.js --check-width CUTOFF WIDTH (2 <= CUTOFF <= 97)");
  console.log(JSON.stringify(check(primes.filter(p=>p<=n),w)));
}
