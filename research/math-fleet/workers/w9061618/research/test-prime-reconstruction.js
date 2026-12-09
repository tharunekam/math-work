// Two independent enumerators: direct four-prime congruences, and two completions per prime divisor.
// Each input record is canonicalized by requiring the upper quotient to be positive.
const isPrime=n=>{if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;};
const list=n=>Array.from({length:n+1},(_,i)=>i).filter(isPrime);
let rows=0,tuples=0,records=0,nonzero=0,ownerCandidates=0,single=0,both=0,owners=0,fullWords=0,confirmedWords=0;
const key=(a,b,c,d)=>[a,b,c,d].join(',');
for (const A of [23,37,53,71,97,127]) for(const B of [7,13,19,29]){
 const upper=list(A).filter(x=>x>Math.max(3,Math.floor(A/3))),small=list(B).filter(x=>x>3);
 const Uset=new Set(upper),Sset=new Set(small);
 const ownerDivs=Array.from({length:2*A*B+1},()=>[]);
 for(const a of upper)for(let j=a;j<ownerDivs.length;j+=a)ownerDivs[j].push(a);
 for(const q of [3,5,7,11,15,21,35,55,105]) for(const r of [3,5,7,11,15,21,35]){
  const src=new Set(),found=new Set(),rowOwners=new Set(),srcWords=new Set(),knownWords=new Set();
  // This auxiliary deterministic word test exercises a stricter test on the recovered labels.
  // It is deliberately independent of residue compatibility.
  const word=x=>x*x+7*(x%5);
  for(const a of upper)for(const c of upper){if(a===c||(c-a)%r!==0)continue;
   for(const b of small)for(const d of small){if(b===d||a*b===c*d||(a*b-c*d)%q!==0)continue;
    const s=key(a,b,c,d);src.add(s);if(word(a)+word(b)===word(c)+word(d))srcWords.add(s);
   }
  }
  const U=Math.floor(A*B/(2*q)),V=Math.floor(A/(2*r));
  for(let i=1;i<=U;i++)for(const u of [i,-i])for(let v=1;v<=V;v++)for(const d of small){
   records++;const w=2*q*u+2*r*v*d;if(w===0)continue;nonzero++;
   for(const a of ownerDivs[Math.abs(w)]){
    ownerCandidates++;const shift=w/a;let valid=0;
    for(const e of [1,-1]){
     const b=d+e*shift,c=a+e*(2*r*v);
     if(!Sset.has(b)||!Uset.has(c))continue;
     const s=key(a,b,c,d);if(found.has(s))throw Error('nonunique oriented record');
     if(a*b-c*d!==e*2*q*u||c-a!==e*2*r*v)throw Error('reconstruction');
     found.add(s);rowOwners.add(a);valid++;
     if(word(a)+word(b)===word(c)+word(d))knownWords.add(s);
    }
    if(valid===1)single++;
    if(valid===2){both++;if((2*r*v)%3!==0||shift%3!==0)throw Error('three-prime obstruction');}
   }
  }
  if(src.size!==found.size||[...src].some(x=>!found.has(x)))throw Error('incomplete exact row');
  if(srcWords.size!==knownWords.size||[...srcWords].some(x=>!knownWords.has(x)))throw Error('word filter');
  rows++;tuples+=src.size;owners+=rowOwners.size;fullWords+=srcWords.size;confirmedWords+=knownWords.size;
 }
}
console.log(JSON.stringify({rows,oriented_records:records,nonzero_records:nonzero,divisor_owner_candidates:ownerCandidates,
  one_legal_orientation:single,two_legal_orientations:both,reconstructed_ordered_tuples:tuples,
  distinct_owners_summed_by_row:owners,auxiliary_word_test_direct:fullWords,auxiliary_word_test_reconstructed:confirmedWords}));