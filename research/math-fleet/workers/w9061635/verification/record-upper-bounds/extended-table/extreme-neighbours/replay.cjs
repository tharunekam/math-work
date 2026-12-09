"use strict";
function extremeNeighbour(plan) {
  const {n, parity, k, upper, maxP}=plan, top=BigInt(upper)+1n;
  const all=[];
  for(let p=2;p<=40000;p++){
    let flag=true;
    for(const q of all){if(q*q>p)break;if(p%q===0){flag=false;break;}}
    if(flag)all.push(p);
  }
  const small=all.filter(p=>p<=maxP && (!parity||p!==2));
  const prefix=[1n];
  for(const p of small)prefix.push(prefix.at(-1)*BigInt(p));
  let leaves=0, total=0;
  const maxSupport=new Set(), near=[], open=[];
  const usedCutoffs={};
  function assess(x,y,m,support){
    const goal=n-k;
    let rest=y;const known=[];
    for(const p0 of all){
      const p=BigInt(p0);
      if(rest%p===0n){known.push(p0);while(rest%p===0n)rest/=p;}
      const missing=goal-known.length;
      if(missing<=0){near.push({x:String(x),m:String(m),known,rest:String(rest),support:support.slice()});return;}
      if(rest < p**BigInt(missing)){
        const b=String(p0<100?100:p0<1000?1000:p0<10000?10000:40000);
        usedCutoffs[b]=(usedCutoffs[b]||0)+1;
        return;
      }
      if(p*p>rest){
        if(rest>1n)known.push(String(rest));
        if(known.length>=goal)near.push({x:String(x),m:String(m),known,rest:"1",support:support.slice()});
        return;
      }
    }
    open.push({x:String(x),m:String(m),known,rest:String(rest),support:support.slice()});
  }
  function rec(i,left,d,chosen) {
    if(left===0){
      leaves++;
      for(let x=d;x<=top;x+=d){
        if(Number(x%2n)!==parity)continue;
        const key=String(x);if(maxSupport.has(key))throw Error("duplicate full support");maxSupport.add(key);
        if(x>1n){total++;assess(x,x-1n,x-1n,chosen);}
        if(x<top){total++;assess(x,x+1n,x,chosen);}
      }
      return;
    }
    for(let h=i;h+left<=small.length;h++){
      if(d*prefix[h+left]>top*prefix[h])break;
      chosen.push(small[h]);rec(h+1,left-1,d*BigInt(small[h]),chosen);chosen.pop();
    }
  }
  rec(0,k,1n,[]);
  return {n,k,parity,upper,prime_bound:maxP,distinct_extreme_sides:maxSupport.size,
          support_leaves:leaves,examined_pairs:total,known_candidates:near,unresolved:open,threshold_cutoffs:usedCutoffs};
}
const plans=[
  {
    "n": 25,
    "parity": 0,
    "k": 16,
    "ratio": 1.957,
    "upper": "63802619805897502530",
    "first_unused": 59,
    "maxP": 103
  },
  {
    "n": 25,
    "parity": 1,
    "k": 15,
    "ratio": 3.915,
    "upper": "63802619805897502530",
    "first_unused": 59,
    "maxP": 207
  },
  {
    "n": 26,
    "parity": 1,
    "k": 16,
    "ratio": 1.967,
    "upper": "1891859025782808017649",
    "first_unused": 61,
    "maxP": 116
  },
  {
    "n": 29,
    "parity": 0,
    "k": 19,
    "ratio": 2.326,
    "upper": "18278792879853273930993830",
    "first_unused": 71,
    "maxP": 155
  },
  {
    "n": 29,
    "parity": 1,
    "k": 18,
    "ratio": 4.652,
    "upper": "18278792879853273930993830",
    "first_unused": 71,
    "maxP": 311
  },
  {
    "n": 30,
    "parity": 0,
    "k": 20,
    "ratio": 1.527,
    "upper": "852499239793154549137029410",
    "first_unused": 73,
    "maxP": 108
  },
  {
    "n": 30,
    "parity": 1,
    "k": 19,
    "ratio": 3.055,
    "upper": "852499239793154549137029410",
    "first_unused": 73,
    "maxP": 216
  },
  {
    "n": 33,
    "parity": 0,
    "k": 22,
    "ratio": 2.946,
    "upper": "9482179937586374370789191935179",
    "first_unused": 83,
    "maxP": 232
  },
  {
    "n": 33,
    "parity": 1,
    "k": 21,
    "ratio": 5.893,
    "upper": "9482179937586374370789191935179",
    "first_unused": 83,
    "maxP": 465
  },
  {
    "n": 34,
    "parity": 1,
    "k": 22,
    "ratio": 1.256,
    "upper": "167794296636709341357863056769894",
    "first_unused": 89,
    "maxP": 104
  },
  {
    "n": 24,
    "parity": 0,
    "k": 15,
    "ratio": 18.92,
    "upper": "11633946302454493380",
    "first_unused": 53,
    "maxP": 889
  },
  {
    "n": 28,
    "parity": 0,
    "k": 18,
    "ratio": 12.543,
    "upper": "1471233513262814351458485",
    "first_unused": 67,
    "maxP": 765
  },
  {
    "n": 24,
    "parity": 1,
    "k": 14,
    "ratio": 37.84,
    "upper": "11633946302454493380",
    "first_unused": 53,
    "maxP": 1778
  }
];
for(const plan of plans)console.log(JSON.stringify(extremeNeighbour(plan)));
