export function testDeferred(highSearch,lowSearch) {
  let state=913, tests=0, exactResidues=0, squareAreas=0;
  const random=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
  for(let trial=0;trial<100;trial++){
    const n=9+random(4),limit=1<<n,threshold=5,low=(1<<threshold)-1;
    const deferred=1<<(threshold+random(n-threshold));
    const all=new Set();
    for(let k=0;k<15;k++){
      let r=0;for(let j=0;j<n;j++)if(random(9)<2)r|=1<<j;
      if(r)all.add(r);
    }
    const masks=[...all], high=masks.filter(x=>(x&~low)&&!(x&deferred));
    const lowRows=masks.filter(x=>!(x&~low)).map(x=>x.toString(16));
    const words=[Uint32Array.from(masks),...Array.from({length:3},()=>new Uint32Array(masks.length))];
    const results=highSearch({columns:()=>({words,size:masks.length,value:i=>BigInt(masks[i])})},n,threshold,1e6,1e6,1,126,0,Infinity,true,BigInt(deferred));
    const expected=new Set(), expectedSquares=new Set(),needHigh=(limit-1)^low^deferred;
    function visit(i,used,lowPhase){
      if(!lowPhase&&(used&needHigh)===needHigh){expected.add(((limit-1)^used).toString(16));visit(0,used,true);return;}
      const rows=lowPhase?lowRows.map(x=>parseInt(x,16)):high;
      if(lowPhase){
        const rem=(limit-1)^used;
        let area=0,top=0;
        for(let j=1;j<=n;j++)if(rem&(1<<(j-1))){area+=j*(j+1);top=j;}
        const side=Math.sqrt(area);
        if(Number.isInteger(side)&&!(side%2)&&top<side)expectedSquares.add(rem.toString(16));
      }
      for(let j=i;j<rows.length;j++)if(!(rows[j]&used))visit(j+1,used|rows[j],lowPhase);
    }
    visit(0,0,false);
    const actual=results.complements.map(x=>x[0]).sort(), wanted=[...expected].sort();
    if(JSON.stringify(actual)!==JSON.stringify(wanted))throw Error("high-cover mismatch");
    const restored=lowSearch(n,results.complements,lowRows,1,126,BigInt(deferred));
    if(JSON.stringify(restored.candidates.map(x=>x.need).sort())!==JSON.stringify([...expectedSquares].sort()))throw Error("square-area mismatch");
    exactResidues+=expected.size;squareAreas+=expectedSquares.size;tests++;
  }
  return {tests,exactResidues,squareAreas};
}