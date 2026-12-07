export function emitHorner(id,s,t) {
  const pad=String(id).padStart(3,"0"),primes=[2,3,5,7,11,13];
  const mon=v=>v.reduce((a,i)=>a*primes[i],1);
  const poly=xs=>"["+xs.map(([v,c])=>[mon(v),c]).sort((a,b)=>a[0]-b[0]).map(([n,c])=>"("+n+","+c+")").join(",")+"]";
  const prior=s.equations.map(e=>poly(e.target));
  const eq=t.equations.map((e,j)=>"⟨"+poly(e.target)+","+e.scale+",[],["+e.combination.map(([tag,i,vs,c])=>"("+(tag===0?j+i:j-1-i)+","+poly([[vs,c]])+")").join(",")+"]⟩");
  const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
  function row(coeff,index,hue) {
    const q=coeff.map(s=>{const [a,b]=s.split("/");return [BigInt(a),BigInt(b||1)]});
    const den=q.reduce((a,[_,b])=>a/gcd(a,b)*b,1n),nums=q.map(([a,b])=>a*(den/b)),d=coeff.length-1;
    const actual=new Map();
    function add(key,c){const v=(actual.get(key)||0n)+c;if(v)actual.set(key,v);else actual.delete(key)}
    for(let j=0;j<=d;j++)add(primes[t.generator]**j*2**(d-j),nums[j]);
    if(hue!==null)add(primes[hue]*2**(d-1),-den);
    const tar=new Map(t.equations[index].target.map(([v,c])=>[mon(v),BigInt(c)]));
    if(tar.size!==actual.size)throw Error("Horner support mismatch");
    const it=[...actual][0];const m=it?it[1]/tar.get(it[0]):1n;
    for(const [n,c]of actual)if(c!==m*tar.get(n))throw Error("Horner coefficient mismatch");
    return "⟨["+nums.join(",")+"],"+den+","+index+","+m+"⟩";
  }
  const model="⟨"+t.generator+","+row(t.minimal,t.degree,null)+",["+t.length_polynomials.map((q,i)=>row(q,t.degree+1+i,i)).join(",")+"]⟩";
  return "import TenUnivariateCore\n\nnamespace Erdos132.TenHornerRow"+pad+"\nopen Erdos132.ReflectedSpectrum (System)\nopen Erdos132.ReflectedSparse (Poly)\nopen Erdos132.TenUnivariate (Model)\n\nset_option maxRecDepth 80000\nset_option maxHeartbeats 20000000\n\ndef prior : List Poly := ["+prior.join(",")+"]\n\ndef data : System := ⟨"+s.palette+","+s.word+",[],[\n    "+eq.join(",\n    ")+"\n  ]⟩\n\ndef model : Model := "+model+"\n\ntheorem checked : data.checkedFrom 10 prior = true := by decide +kernel\n\ntheorem decoded : model.checked (data.equations.map (fun e => e.target)) = true := by decide +kernel\n\nend Erdos132.TenHornerRow"+pad+"\n\n#print axioms Erdos132.TenHornerRow"+pad+".checked\n#print axioms Erdos132.TenHornerRow"+pad+".decoded\n";
}
