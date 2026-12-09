// Exact finite checks for the sliding-log energy handoff.
// These are sanity checks, not Lean proof or evidence of existence of a Sidon set.
function audit() {
  let vectors=0, blocks=0, defects=0, telescopes=0, rationalCaps=0;
  // 8 unit cells, all integer slopes 0,1,2,3. Every contiguous block.
  for(let mask=0;mask<65536;mask++){
    const p=Array.from({length:8},(_,i)=>(mask>>(2*i))&3);
    vectors++;
    for(let l=0;l<8;l++)for(let h=l+1;h<=8;h++){
      const q=p.slice(l,h), n=q.length;
      const a=q.reduce((s,x)=>s+x,0), e=q.reduce((s,x)=>s+x*x,0);
      let pair=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pair+=(q[i]-q[j])**2;
      if(n*e-a*a!==pair||pair<0)throw Error("defect identity");
      blocks++;defects++;
    }
    // Nested dyadic intervals [0,1],[1,2],[2,4],[4,8].
    const cuts=[0,1,2,4,8];let sum=0,maxE=0;
    for(let j=0;j<4;j++){
      const q=p.slice(cuts[j],cuts[j+1]);const a=q.reduce((s,x)=>s+x,0),e=q.reduce((s,x)=>s+x*x,0);
      sum+=a;maxE=Math.max(maxE,e);
    }
    if(sum!==p.reduce((s,x)=>s+x,0))throw Error("telescope");
    telescopes++;
    // (1+sqrt(2))^2 < 6, so R(8)^2 <= 6*8*maxE (including initial cell).
    if(sum*sum>48*maxE)throw Error("rational cap");
    rationalCaps++;
  }
  return {vectors,blocks,defects,telescopes,rationalCaps,status:"passed",proof_certificate:false};
}

console.log(JSON.stringify(audit(),null,2));
