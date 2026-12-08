// Verify genuine ordinary finite partitions using exact rational inequalities.
// Each ternary generator selects all host colours and all consecutive cut patterns.
function replay() {
  let configurations=0, longCells=0, qualifying=0, mixedSigns=0;
  for(let M=1;M<=8;M++) for(let mask=0;mask<2**M;mask++) {
    const red=Array.from({length:M},(_,i)=>(mask>>i)&1), R=red.reduce((a,b)=>a+b,0);
    for(let cuts=0;cuts<2**(M-1);cuts++) {
      const m=[],v=[];let start=0,count=0; 
      for(let i=0;i<M;i++) { count+=red[i];
        if(i===M-1||((cuts>>i)&1)) {const n=i-start+1;m.push(n);v.push(M*count-R*n);start=i+1;count=0;}}
      if(v.reduce((a,b)=>a+b,0)!==0) throw Error('coverage');
      const abs=v.reduce((a,b)=>a+Math.abs(b),0),pos=v.reduce((a,b)=>a+Math.max(0,b),0);
      if(abs!==2*pos)throw Error('signs');
      if(v.some(x=>x<0)&&v.some(x=>x>0))mixedSigns++;
      for(let L=1;L<=M;L++) {configurations++;
        const small=m.reduce((a,n)=>a+(n<L?n:0),0);
        // gamma=1/16, discrepancy integers scaled by M
        if(16*small>M||16*abs<6*M*M)continue;
        qualifying++;
        let found=0;for(let i=0;i<m.length;i++)if(m[i]>=L&&16*v[i]>=M*m[i])found++;
        if(!found)throw Error('red gain');longCells+=found;
      }
    }
  }
  return {configurations,qualifying,mixedSigns,longCells};
}
console.log(JSON.stringify(replay()));
