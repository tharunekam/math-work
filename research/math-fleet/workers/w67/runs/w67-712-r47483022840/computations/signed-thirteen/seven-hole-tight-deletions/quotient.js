function verifyTightQuotient(){
 const choose=(n,k)=>{let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return v;};
 const pop=x=>{let total=0;while(x){x&=x-1;total++}return total;};
 const summary=[];
 for(const z of [5,6]){
  const pairs=[],triples=[];
  for(let mask=0;mask<1<<z;mask++){if(pop(mask)===2)pairs.push(mask);if(pop(mask)===3)triples.push(mask);}
  const tt=pairs.length;
  for(let m=1;m<=13-z;m++){
   const nLow=13-z-m;
   if(3*m+nLow>20||3*m+2*nLow<20)continue;
   const counts={holeSets:0,correctSize:0,partialPair:0,density:0,forcedCommon:0,survivors:0};
   for(let bits=0;bits<1<<triples.length;bits++){
    const M=pop(bits);if(M>7||3*z>7+2*M)continue;
    counts.holeSets++;
    const ZH=triples.filter((_,j)=>bits>>j&1);
    // A tight vertex has 3+s incidents, and the global excess s sums to two.
    const excess=Array.from({length:z},(_,v)=>Math.max(0,ZH.filter(h=>h>>v&1).length-3)).reduce((a,b)=>a+b,0);
    if(excess>2||3*z+excess>7+2*M)continue;
    counts.correctSize++;
    const needed=pairs.map(pair=>4+2*ZH.filter(h=>(h&pair)===pair).length-m);
    if(needed.some(k=>k<0||k>nLow)){counts.partialPair++;continue;}
    const L=z*(8-z)-(m-1),base=Math.floor(L/nLow),rem=L-base*nLow;
    const missing=nLow*tt-needed.reduce((a,b)=>a+b,0);
    if(nLow===0||L>z*nLow||missing<(nLow-rem)*choose(base,2)+rem*choose(base+1,2)){counts.density++;continue;}
    const forced=pairs.filter((_,i)=>needed[i]===nLow);
    const independent=Array.from({length:1<<z},(_,i)=>i).filter(A=>forced.every(edge=>(A&edge)!==edge));
    const alpha=Math.max(...independent.map(pop)); 
    if(nLow*alpha<L){counts.density++;continue;}
    if(nLow*alpha===L){
     const common=independent.filter(A=>pop(A)===alpha).reduce((a,b)=>a&b,(1<<z)-1);
     if(common&&z-1+nLow>7){counts.forcedCommon++;continue;}
    }
    counts.survivors++;
   }
   summary.push({tight:z,high:m,counts});
  }
 }
 if(summary.some(s=>s.counts.survivors))throw Error("unexcluded marked incidence");
 return summary;
}
console.log(JSON.stringify(verifyTightQuotient(),null,2));
