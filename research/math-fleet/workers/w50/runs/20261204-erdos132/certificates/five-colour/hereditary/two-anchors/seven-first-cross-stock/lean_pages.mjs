export function makeSources(reports) {
  const files=new Map,integer=x=>String(x),list=a=>"["+a.map(b=>Array.isArray(b)?list(b):integer(b)).join(",")+"]";
  const cuts=cs=>"["+cs.map(([a,j])=>a==="zero"?".zero":"."+a+" "+j).join(",")+"]";
  const datum=r=>{
    if(r.siteID===-3)return ".center";
    if(r.siteID===-2)return ".unit";
    if(r.siteID===-1)return ".constant "+cuts(r.phase)+" "+list(r.g)+" "+list(r.mu)+" ("+r.c+")";
    const ds=r.witnesses.map(q=>"⟨"+list(q.e)+",⟨"+[q.U,q.V,q.lam,q.mu].map(list).join(",")+",("+q.c+")⟩⟩");
    return ".fourth "+cuts(r.phase)+" "+list(r.g)+" "+r.siteID+" #[\n    "+ds.join(",\n    ")+"\n  ]";
  };
  const modulus="[1,1,1,1,1,1,1]", checks=[];
  for(let j=0;j<10;j++){
    const name="SevenSpokePage"+j;let code="import FourSpokeCertificateCore\n\nnamespace Erdos132."+name+"\nopen FourSpokeTapeChart IntegerPolynomialTape\n\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n";
    for(let k=0;k<10;k++){
      const o=reports.find(q=>q.anchor[1]===j&&q.anchor[2]===k);
      if(!o)throw Error("missing seventh-root row");
      code+="def data"+k+" : Evidence := "+datum(o)+"\n\ntheorem check"+k+" : accepted 7 "+modulus+" 3 "+j+" "+k+" data"+k+"=true := by decide +kernel\n\n";
      checks.push("  · exact ⟨_,SevenSpokePage"+j+".check"+k+"⟩");
    }
    code+="end Erdos132."+name+"\n";
    for(let k=0;k<10;k++)code+="#print axioms Erdos132."+name+".check"+k+"\n";
    files.set(name,code);
  }
  let bridge="import FourSpokeTerminal\n"+Array.from({length:10},(_,j)=>"import SevenSpokePage"+j).join("\n")+"\n\nnamespace Erdos132.SevenFourSpoke\nopen Erdos132.IntegerPolynomialTape Erdos132.FourSpokeTapeChart\n\n";
  bridge+="theorem table (j k : Fin 10) : ∃cert : Evidence,accepted 7 "+modulus+" 3 j.val k.val cert=true := by\n  fin_cases j <;> fin_cases k\n"+checks.join("\n")+"\n\n";
  bridge+="theorem normalized {z w x : ℂ} (prim : IsPrimitiveRoot z 7) (wu : ‖w‖=1) (away : w^14≠1) (nc : x≠0) (oc : ‖x‖≠1)\n    (marked : dist x 1=FourSpokeChart.old 7 z w 3)\n    (covered : ∀t<7,∃h<10,dist x (z^t)=FourSpokeChart.old 7 z w h) : False := by\n  have vanish : val z "+modulus+"=0 := by\n    have h:=prim.geom_sum_eq_zero (by decide)\n    norm_num [Finset.sum_range_succ] at h\n    simp only [val,Int.cast_one,Int.cast_zero,mul_zero,add_zero]\n    linear_combination h\n  obtain ⟨j,hj,b⟩:=covered 1 (by decide)\n  obtain ⟨k,hk,c⟩:=covered 2 (by decide)\n  obtain ⟨cert,passed⟩:=table ⟨j,hj⟩ ⟨k,hk⟩\n  exact FourSpokeTerminal.contradiction (by decide : 3≤7) prim wu away nc oc _ vanish 3 j k (by decide) hj hk marked (by simpa using b) c covered cert passed\n\nend Erdos132.SevenFourSpoke\n#print axioms Erdos132.SevenFourSpoke.table\n#print axioms Erdos132.SevenFourSpoke.normalized\n";
  files.set("SevenFourSpoke",bridge);
  return files;
}
