// Exact finite verification of the two-stage matching partition, including odd cyclic groups.
function check(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 let cnt={rows:0,plus:0,cyclicPlus:0,blocks:0,pairSupports:0,colourings:0,prefixChecks:0,colouredTriples:0};
 let seed=782367823;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 function test(A,mod=0,expect=false){
  cnt.rows++;let pairs=new Map(),triples=new Map(),n=A.length,E=new Map();
  const put=(M,s,indices)=>{let key=mod?s%mod:s;if(!M.has(key))M.set(key,[]);M.get(key).push([...new Set(indices)])};
  for(let i=0;i<n;i++)for(let j=i;j<n;j++){put(pairs,A[i]+A[j],[i,j]);for(let k=j;k<n;k++)put(triples,A[i]+A[j]+A[k],[i,j,k])}
  for(let L of triples.values())for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){if(!L[i].some(x=>L[j].includes(x))){assert(!expect,"planted plus invalid");return}}
  cnt.plus++;if(mod)cnt.cyclicPlus++;
  for(let L of pairs.values())for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){
    let e=[...new Set([...L[i],...L[j]])].sort((a,b)=>a-b);assert(e.length===3||e.length===4,"pair support");E.set(e.join(","),e);
  }
  let edges=[...E.values()];cnt.pairSupports+=edges.length;
  for(let trial=0;trial<4;trial++){
   let used=new Set(),blocks=[], es=edges.slice(), order=Array.from({length:n},(_,i)=>i);
   function shuffle(a){for(let i=a.length-1;i>0;i--){let j=rnd()%(i+1);[a[i],a[j]]=[a[j],a[i]]}}
   shuffle(es);shuffle(order);
   for(let size of [4,3])for(let e of es)if(e.length===size&&e.every(x=>!used.has(x))){blocks.push(e.slice());for(let x of e)used.add(x)}
   for(let e of es)assert(blocks.some(b=>e.filter(x=>b.includes(x)).length>=2),"two-point block coverage");
   cnt.blocks+=blocks.length;
   let rank=new Map(order.map((x,i)=>[x,i])),col=Array(n).fill(0);
   for(let b of blocks){b.sort((a,b)=>rank.get(a)-rank.get(b));for(let i=0;i<b.length;i++)col[b[i]]=i}
   let total=0;for(let i=0;i<n;i++){if(col[order[i]]===0)total++;assert(4*total>=i+1,"arbitrary-order prefix");cnt.prefixChecks++}
   for(let color=0;color<4;color++){
    let B=A.filter((_,i)=>col[i]===color), seen=new Set();
    for(let i=0;i<B.length;i++)for(let j=i;j<B.length;j++)for(let k=j;k<B.length;k++){
     let s=B[i]+B[j]+B[k];if(mod)s%=mod;assert(!seen.has(s),"ordinary B3 class");seen.add(s);cnt.colouredTriples++;
    }
   }
   cnt.colourings++;
  }
 }
 for(let mask=0;mask<4096;mask++)test(Array.from({length:12},(_,i)=>i).filter(i=>mask&(1<<i)));
 for(let q of [7,9,11,13])for(let mask=0;mask<(1<<q);mask++)test(Array.from({length:q},(_,i)=>i).filter(i=>mask&(1<<i)),q);
 for(let p of [5,7,11,13,17,19,23,29,31]){
   let base=3*p,P=Array.from({length:p},(_,i)=>i+base*(i*i%p)+base*base*(i*i*i%p)).sort((a,b)=>a-b), A=P.flatMap(x=>[4*x,4*x+1]);test(A,0,true);test(A,3*A[A.length-1]+5-((3*A[A.length-1]+5)%2)+1,true);
 }
 return cnt;
}
console.log(JSON.stringify(check()));
