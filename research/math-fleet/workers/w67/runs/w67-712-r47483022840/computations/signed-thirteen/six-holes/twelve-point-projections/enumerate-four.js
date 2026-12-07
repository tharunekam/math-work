function enumerateFourHoleSystems() {
  const perm=[];
  function permutations(bits, p) {
    if(p.length===4){perm.push(Array.from({length:16},(_,m)=>p.reduce((v,x,i)=>v|(((m>>i)&1)<<x),0)));return;}
    for(let i=0;i<4;i++)if(!(bits&(1<<i)))permutations(bits|(1<<i),p.concat(i));
  }
  permutations(0,[]);
  const weights=Array.from({length:16},(_,m)=>[0,1,2,3].filter(k=>m&(1<<k)));
  const codes=new Set();
  let labelledColumnSystems=0,distinctEdges=0;
  function visit(m,tally,count,rows){
    if(m===16){
      if(tally.some(x=>x!==3)||count>12)return;
      labelledColumnSystems++;
      const masks=Array.from({length:4},(_,j)=>rows.reduce((v,x,i)=>v|(((x>>j)&1)<<i),0));
      if(new Set(masks).size!==4)return;
      distinctEdges++;
      let best;
      for(const p of perm){
        const list=rows.map(m=>p[m]).sort((a,b)=>a-b);
        const code="0".repeat(12-count)+list.map(x=>x.toString(16)).join("");
        if(best===undefined||code<best)best=code;
      }
      codes.add(best);
      return;
    }
    const keys=weights[m],max=Math.min(12-count,...keys.map(j=>3-tally[j]));
    for(let i=0;i<=max;i++){
      // If all remaining masks lack a column whose capacity is not met,
      // the leaf test will reject it without affecting completeness.
      visit(m+1,tally,count+i,rows);
      if(i<max){for(const j of keys)tally[j]++;rows.push(m);}
    }
    for(const j of keys)tally[j]-=max;
    rows.length-=max;
  }
  visit(1,[0,0,0,0],0,[]);
  return {labelledColumnSystems,distinctEdges,canonical:[...codes].sort()};
}
module.exports={enumerateFourHoleSystems};
