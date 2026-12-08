function buildWindowLean(profiles){
  const files={}, primeNodes=new Map(),primeSource=[];
  function factors(x){const f=[];for(let q=2;q*q<=x;q+=q===2?1:2)while(x%q===0){f.push(q);x/=q}if(x>1)f.push(x);return f}
  function pow(g,e,p){let a=BigInt(g),n=BigInt(e),m=BigInt(p),v=1n;for(;n;n/=2n,a=a*a%m)if(n%2n)v=v*a%m;return v}
  function primeProof(p){
    if(primeNodes.has(p))return;
    let lines=[];if(p<10000){if(factors(p).join(",")!==String(p))throw Error("composite leaf "+p);lines.push("  decide +kernel")}
    else{
      const ps=factors(p-1),unique=[...new Set(ps)];if(ps.reduce((a,b)=>a*b,1)!==p-1)throw Error("factorization");
      for(const q of unique)primeProof(q);
      let g=2;while(pow(g,p-1,p)!==1n||unique.some(q=>pow(g,(p-1)/q,p)===1n))if(++g>p)throw Error("no primitive root");
      const bits=e=>"["+e.toString(2).split("").reverse().map(v=>v==="1"?"true":"false").join(",")+"]";
      lines.push("  apply prime_of_checked "+p+" "+g+" ["+ps.join(",")+"] (by decide +kernel)");
      lines.push("  · exact power_one "+bits(p-1)+" (by decide +kernel) (by decide +kernel)");
      lines.push("  ·");
      for(const q of unique)lines.push("    have h"+q+" : ("+g+" : ZMod "+p+")^(("+p+"-1)/"+q+")≠1 := power_ne_one "+bits((p-1)/q)+" (by decide +kernel) (by decide +kernel)");
      lines.push("    exact ⟨"+ps.flatMap(q=>["prime_"+q,"h"+q]).concat(["True.intro"]).join(",")+"⟩")
    }
    primeSource.push("theorem prime_"+p+" : Nat.Prime "+p+" := by\n"+lines.join("\n"));primeNodes.set(p,true)
  }
  const fib=[0,1];for(let i=2;i<=62;i++)fib.push(fib[i-2]+fib[i-1]);
  for(const o of profiles){
    const n=o.n, name="FourthWindow"+n, l=o.positive.map(x=>x.p), neg=new Map(o.negative), pos=new Set(l);
    for(const p of l)primeProof(p);
    let rows=[];for(let s=2;s<62;s++){let cells=[];for(let t=2;t<32;t++){const u=fib[s]+fib[t]**2,p=n-u;
      if(p<3||p%2===0||(fib[s]%2===0&&fib[t]%2===0)||pos.has(p))continue;
      const d=neg.get(u);if(!d||d<2||d>=p||p%d!==0)throw Error("missing exact factor "+p);cells.push("    | "+t+" => "+d)}
      if(cells.length)rows.push("  | "+s+" => fun j => match j with\n"+cells.join("\n")+"\n    | _ => 1")}
    let out="import FourthWindowKernel\nimport FourthWindowPrimes\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace A154258.FourthWindow."+name+"\nopen A154258.FourthWindowPrimes\n\n"+
      "private def cert : ℕ → ℕ → ℕ\n"+rows.join("\n")+"\n  | _ => fun _ => 1\n"+
      "private def data : Case := ⟨"+n+",["+l.join(",")+"],cert⟩\n"+
      "\nprivate theorem checked : Checked data := by decide +kernel\n"+
      "\ntheorem only_these {p : ℕ} (h : RepresentsWith "+n+" p) : p∈["+l.join(",")+"] :=\n  complete (c:=data) checked (by decide +kernel) h\n";
    for(const {p,s,t} of o.positive)out+="\nprivate theorem witness_"+p+" : RepresentsWith "+n+" "+p+" := by\n  refine ⟨prime_"+p+",by decide +kernel,"+s+","+t+",by decide,by decide,?_,?_⟩\n  · have z : Odd (fibPair "+s+").1 ∨ Odd (fibPair "+t+").1 := by decide +kernel\n    simpa only [fibPair_eq] using z\n  · have z : "+p+"+(fibPair "+s+").1+(fibPair "+t+").1^2="+n+" := by decide +kernel\n    simpa only [fibPair_eq] using z\n";
    out+="\ntheorem exact_profile (p : ℕ) : RepresentsWith "+n+" p ↔ p∈["+l.join(",")+"] := by\n  constructor\n  · exact only_these\n  · intro mem\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem\n    rcases mem with "+l.map(()=>"rfl").join("|")+"\n"+l.map(p=>"    · exact witness_"+p).join("\n")+"\n";
    out+="\ntheorem count_distinct : (["+l.join(",")+"] : List ℕ).Nodup ∧ (["+l.join(",")+"] : List ℕ).length="+l.length+" := by decide +kernel\n\n#print axioms exact_profile\n#print axioms count_distinct\nend A154258.FourthWindow."+name+"\n";
    files[name+".lean"]=out;
  }
  const chunks=[],byPrime=new Map;let chunk=[],size=0;for(const line of primeSource){if(size+line.length>40000){chunks.push(chunk);chunk=[];size=0}chunk.push(line);size+=line.length}if(chunk.length)chunks.push(chunk);
  const names=chunks.map((group,i)=>"FourthPratt"+String(i+1).padStart(3,"0"));
  for(let i=0;i<chunks.length;i++)for(const line of chunks[i])byPrime.set(line.match(/^theorem prime_(\d+)/)[1],i);
  for(let i=0;i<chunks.length;i++){const imports=new Set(["KernelPratt"]);for(const line of chunks[i])for(const hit of line.matchAll(/\bprime_(\d+)\b/g)){const prev=byPrime.get(hit[1]);if(prev===undefined||prev>i)throw Error("primality dependency out of order");if(prev<i)imports.add(names[prev])}
    files[names[i]+".lean"]=[...imports].map(m=>"import "+m).join("\n")+"\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000\nnamespace A154258.FourthWindowPrimes\nopen A154258.KernelPratt\n\n"+chunks[i].join("\n\n")+"\n\nend A154258.FourthWindowPrimes\n"}
  files["FourthWindowPrimes.lean"]=names.map(n=>"import "+n).join("\n")+"\n";return {files,prime_nodes:primeNodes.size};
}
module.exports={buildWindowLean};
