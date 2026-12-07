function expandedMinor(word,k,[b,r,t]) {
  const primes=[2,3,5,7,11,13,17,19];
  function table(i,j) {
    if (i===j) return [];
    if (j<i) [i,j]=[j,i];
    const p=i*(19-i)/2+j-i-1;
    const digit=Number(BigInt(word)>>BigInt(3*p)&7n)%k;
    return [[primes[digit],1]];
  }
  function add(a,b) {
    const map=new Map(b);
    for (const [i,c] of a) {const sum=(map.get(i)||0)+c;if(sum)map.set(i,sum);else map.delete(i);}
    return [...map].sort((a,b)=>a[0]-b[0]);
  }
  const sub=(a,b)=>add(a,b.map(([i,c])=>[i,-c]));
  const mul=(a,b)=>a.reduce((s,[i,c])=>add(s,b.map(([j,d])=>[i*j,c*d])),[]);
  const m=(i,j)=>sub(add(table(b,r[i]),table(b,t[j])),table(r[i],t[j]));
  const cof=(u,v)=>sub(mul(m(1,u),m(2,v)),mul(m(1,v),m(2,u)));
  return add(sub(mul(m(0,0),cof(1,2)),mul(m(0,1),cof(0,2))),mul(m(0,2),cof(0,1)));
}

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
  const literals=s.minors.map(c=>"["+expandedMinor(s.word,s.palette,c).map(([key,v])=>"("+key+","+v+")").join(",")+"]");
  const codes=s.minors.map(([base,r,t])=>hex([base,...r,...t]));
  const m=(i)=>"Erdos132.ReflectedPattern.minor (Erdos132.ReflectedPattern.table 10 "+s.palette+" "+s.word+") "+codes[i];
  const cached = literals.map((v,i)=>"private theorem minor"+i+" : "+m(i)+" = "+v+" := by decide +kernel").join("\n\n")+"\n\n"+
    "private theorem bank : data.codes.map (Erdos132.ReflectedPattern.minor (Erdos132.ReflectedPattern.table 10 data.palette data.word)) = ["+literals.join(",")+"] := by\n"+
    "  change ["+literals.map((_,i)=>m(i)).join(",")+"] = _\n  simp only ["+literals.map((_,i)=>"minor"+i).join(",")+"]\n\n";
  return "import SpectrumDimensions\n\nnamespace Erdos132."+name+"\nopen Erdos132.ReflectedSpectrum (System)\n\n"+
    "set_option maxRecDepth 80000\nset_option maxHeartbeats 20000000\n\n"+
    "def data : System := ⟨"+s.palette+","+s.word+",["+s.minors.map(([base,r,t])=>hex([base,...r,...t])).join(",")+"],[\n"+
    equations.join(",\n")+"\n  ]⟩\n\n"+cached+"theorem checked : data.checkedAt 10=true := by\n  unfold System.checkedAt System.checkedFrom\n  rw [bank]\n  decide +kernel\n\n"+
    "end Erdos132."+name+"\n\n#print axioms Erdos132."+name+".checked\n";
}
