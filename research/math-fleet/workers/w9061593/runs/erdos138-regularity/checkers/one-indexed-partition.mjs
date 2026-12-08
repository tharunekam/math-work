// Split every head singleton from ordinary positive-step arithmetic progressions.
function check() {
  let geometries=0,cutoffs=0,colourCases=0,gained=0,headBelowStep=0;
  for(let start=1;start<=24;start++)for(let q=1;q<=20;q++)for(let n=0;n<=7;n++){
    const old=Array.from({length:n+1},(_,j)=>start+j*q);
    const split=[[start-1+1],Array.from({length:n},(_,j)=>start+(j+1)*q)];
    if(old.join()!==split.flat().join())throw Error('bijection');
    geometries++;if(start<q)headBelowStep++;
    for(let l=0;l<=2*(n+2);l++){const short=split.reduce((a,s)=>a+(2*s.length<l?s.length:0),0);
      if(short>1+(2*old.length<l+2?old.length:0))throw Error('cutoff');cutoffs++;}
    for(let c=0;c<2**(n+1);c++){const balance=old.map((_,j)=>((c>>j)&1)?3:-4);
      const u=Math.abs(balance.reduce((a,b)=>a+b,0)),v=Math.abs(balance[0])+Math.abs(balance.slice(1).reduce((a,b)=>a+b,0));
      if(u>v)throw Error('lost signed mass');colourCases++;if(v>u)gained++;}
  }
  return {geometries,cutoffs,colourCases,gained,headBelowStep};
}
console.log(JSON.stringify(check()));
