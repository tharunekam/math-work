function generatePrimeModule(rec,name){
 const n=rec.n,k=BigInt(rec.k),m=BigInt(rec.m),r=BigInt(rec.r),p=BigInt(rec.p);
 function pow(a,b,q){let z=1n;while(b){if(b%2n)z=z*a%q;a=a*a%q;b/=2n}return z}
 function inverse(x,q){let a=x%q,b=q,u=1n,v=0n;while(b){const t=a/b;[a,b]=[b,a%b];[u,v]=[v,u-t*v]}if(a!==1n)return null;return (u%q+q)%q}
 let g=2n,wP,invP;for(;;g++){wP=pow(g,(p-1n)/(8n*r),p);invP=[2n,r].map(q=>inverse((pow(wP,8n*r/q,p)-1n+p)%p,p));if(invP.every(x=>x!==null)&&pow(wP,8n*r,p)===1n)break}
 let wr=pow(BigInt(rec.r_proth),k,r),wm=pow(BigInt(rec.m_proth),k,m);
 let text=["import KnownOrder","","set_option maxHeartbeats 0","set_option maxRecDepth 1000000","namespace A154258."+name,"open A154258.KernelPratt A154258.Pocklington","","def root : ℕ := "+m,"def auxiliary : ℕ := "+r,"def residual : ℕ := "+p,""];
 for(const [who,number,F,w,qs,proofs]of [["auxiliary",r,2n**BigInt(n-3),wr,[2n],null],["root",m,2n**BigInt(n),wm,[2n],null],["residual",p,8n*r,wP,[2n,r],invP]]){
 const label=who==="residual"?"8*auxiliary":"2^"+(who==="root"?n:n-3);const bs=(e)=>"(lowBits "+e.toString(2).length+" "+e+")";
 text.push("theorem "+who+"_prime : "+who+".Prime := by","  apply prime_of_large_order (F := "+label+") (by decide +kernel) (by decide +kernel)","    (by decide +kernel) ("+w+" : ZMod "+who+")","  · exact power_one "+bs(F)+" (by decide +kernel) (by decide +kernel)","  · intro q hq divides");
 if(qs.length===1)text.push("    obtain rfl := prime_divisor_two_power hq divides");else text.push("    rcases prime_divisor_eight_times hq auxiliary_prime divides with e|e <;> subst q");
 qs.forEach((q,i)=>{const inv=proofs?proofs[i]:inverse((pow(w,F/q,number)-1n+number)%number,number),qsLean=q===2n?"2":"auxiliary",space=qs.length===2?"    · ":"    ";text.push(space+"exact unit_check "+who+" "+w+" (("+label+")/"+qsLean+") "+inv,"        "+bs(F/q)+" (by decide +kernel) (by decide +kernel)")});text.push("")}
 text.push("theorem original_representation : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧","    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p+Nat.fib s+(Nat.fib t)^2 = root^2+11 := by","  exact ⟨residual,10,3,residual_prime,by decide +kernel,by decide,by decide,","    Or.inl (by decide),by decide +kernel⟩","","#print axioms root_prime","#print axioms residual_prime","#print axioms original_representation","end A154258."+name);
 return text.join("\n")+"\n";
}
module.exports={generatePrimeModule};
