export function emit(id,s) {
  const name="TenGramRow"+String(id).padStart(3,"0"), primes=[2,3,5,7,11,13];
  const mon=x=>x.reduce((z,i)=>z*primes[i],1);
  const poly=a=>"["+a.map(([v,c])=>[mon(v),c]).sort((p,q)=>p[0]-q[0]).map(([m,c])=>"("+m+","+c+")").join(",")+"]";
  const hex=a=>"0x"+a.reduceRight((z,n)=>16*z+n,0).toString(16);
  const equations=s.equations.map((eq,j)=>{
    const factors=eq.nonzero.map(([i,k])=>"("+i+","+(k===null?0:k+1)+")");
    const combination=eq.combination.map(([tag,i,exp,c])=>"("+(tag===0?j+i:j-1-i)+","+poly([[exp,c]])+")");
    return "    ⟨"+poly(eq.target)+","+eq.scale+",["+factors.join(",")+"],["+combination.join(",")+"]⟩";
  });
  return "import SpectrumDimensions\n\nnamespace Erdos132."+name+"\nopen Erdos132.ReflectedSpectrum (System)\n\n"+
    "set_option maxRecDepth 80000\nset_option maxHeartbeats 20000000\n\n"+
    "def data : System := ⟨"+s.palette+","+s.word+",["+s.minors.map(([base,r,t])=>hex([base,...r,...t])).join(",")+"],[\n"+
    equations.join(",\n")+"\n  ]⟩\n\ntheorem checked : data.checkedAt 10=true := by decide +kernel\n\n"+
    "end Erdos132."+name+"\n\n#print axioms Erdos132."+name+".checked\n";
}
