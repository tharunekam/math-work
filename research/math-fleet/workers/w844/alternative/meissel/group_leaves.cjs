"use strict";
const {makeRoughIndex} = require("./rough_rank_index.cjs");

// Descending primes enumerate each squarefree product exactly once. A signed
// denominator d represents mu(|d|) times the remaining Legendre row at floor(x/|d|).
function groupLeaves(target) {
  const {x, z: limit, a: last} = target, index = makeRoughIndex(limit);
  if (index.pi[target.y] !== last) throw Error("Unexpected prime rank");
  const products = new Int32Array(limit+2), primeWeights = new Int32Array(limit+1);
  let used=1, ordinary=0, easyConstant=0, easyTotal=0, roughTotal=0, stages=[];
  products[0]=1;
  for (let a=last; a>6; a--) {
    const p=index.primes[a-1], prev=index.primes[a-2], rank=a-1;
    const atStart=used, grouped=new Map();
    let easy=0, trivial=0, hard=0, newLarge=0;
    for (let i=0; i<atStart; i++) {
      const signed=products[i], d=Math.abs(signed)*p, weight=signed>0?-1:1;
      const n=Math.floor(x/d);
      if (n>limit) {
        if (used===products.length || d>limit) throw Error("Denominator outside allocation");
        products[used++]=weight*d; newLarge++;
      } else if (n<prev) {
        trivial++; easyConstant+=weight*(n>0?1:0);
      } else if (n<(prev+1)*(prev+1)) {
        easy++; primeWeights[n]+=weight; easyConstant+=weight*(1-rank);
      } else {
        hard++; grouped.set(n,(grouped.get(n)??0)+weight);
      }
    }
    let active=0,signedTotal=0,modulus=0;
    for (const [n,weight] of grouped) if (weight) {
      active++; modulus+=Math.abs(weight);
      signedTotal+=weight*index.rough(n,rank);
    }
    roughTotal+=signedTotal;
    stages.push({rank,prime:prev,large_in:atStart,new_large:newLarge,easy,trivial,
                 rough_queries:hard,distinct:grouped.size,nonzero:active,
                 absolute_multiplicity:modulus,contribution:signedTotal});
  }
  const wheel=new Uint32Array(30031);
  for(let n=1;n<=30030;n++)
    wheel[n]=wheel[n-1]+Number(index.primes.slice(0,6).every(p=>n%p!==0));
  for(let i=0;i<used;i++) {
    const n=Math.floor(x/Math.abs(products[i]));
    ordinary+=Math.sign(products[i])*(Math.floor(n/30030)*wheel[30030]+wheel[n%30030]);
  }
  let primeQueries=0,primeMultiplicity=0;
  for(let n=0;n<=limit;n++) if(primeWeights[n]){
    primeQueries++;primeMultiplicity+=Math.abs(primeWeights[n]);
    easyTotal+=primeWeights[n]*index.pi[n];
  }
  const rough=ordinary+easyConstant+easyTotal+roughTotal;
  if (![ordinary,easyConstant,easyTotal,roughTotal,rough].every(Number.isSafeInteger)) throw Error("Integer overflow");
  return {x,limit,prime_rank:last,ordinary_products:used,ordinary,constant_term:easyConstant,
          weighted_prime_rank_term:easyTotal,prime_queries:primeQueries,absolute_prime_weights:primeMultiplicity,
          weighted_rough_term:roughTotal,rough,summary:{
            raw_bounded_queries:stages.reduce((n,s)=>n+s.easy+s.trivial+s.rough_queries,0),
            square_cut_queries:stages.reduce((n,s)=>n+s.easy,0),
            trivial_queries:stages.reduce((n,s)=>n+s.trivial,0),
            geometric_rank_queries:stages.reduce((n,s)=>n+s.rough_queries,0),
            nonzero_grouped_rank_queries:stages.reduce((n,s)=>n+s.nonzero,0),
            nonempty_rough_rows:stages.filter(s=>s.nonzero>0).length},stages};
}

function controls(){
  let checked=0;
  for(const x of [4096,4127,59049,130321,1048576]){
    const z=Math.floor(Math.sqrt(x)), index=makeRoughIndex(z);
    for(let a=6;a<=Math.min(index.primes.length,14);a++){
      const y=index.primes[a-1], expected=new Uint8Array(x+1).fill(1);
      expected[0]=0;
      for(const p of index.primes.slice(0,a))
        for(let k=p;k<=x;k+=p) expected[k]=0;
      const want=expected.reduce((s,n)=>s+n,0), got=groupLeaves({x,z,y,a}).rough;
      if(want!==got) throw Error("Fixed sieve control failed at "+x+"/"+a);
      checked++;
    }
  }
  return checked;
}
module.exports={groupLeaves,controls};
if(require.main===module){
  const fs=require("node:fs");
  const [spec,which]=process.argv.slice(2), target=JSON.parse(fs.readFileSync(spec,"utf8"))[Number(which)];
  const tested=controls(), result=groupLeaves(target);
  if(result.rough!==target.rough) throw Error("Complete endpoint disagrees");
  console.log(JSON.stringify({controls:tested,...result}));
}
