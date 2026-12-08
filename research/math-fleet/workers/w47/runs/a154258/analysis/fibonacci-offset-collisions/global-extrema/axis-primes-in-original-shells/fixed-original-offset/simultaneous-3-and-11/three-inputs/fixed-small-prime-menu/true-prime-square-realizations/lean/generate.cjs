function profileLean(pack,id){
 const s=pack.search,m=BigInt(s.m),C=m*m,positives=s.positives||[{h:s.h,d:s.d,p:s.p,labels:s.labels}]; const ps=new Set(positives.map(x=>x.d));
 const f=[0,1];while(f.at(-1)<9000)f.push(f.at(-1)+f.at(-2));const u=new Set;for(const h of[3,11,27])for(let i=2;f[i]<9000;i++)for(let j=2;f[i]+f[j]**2<9000;j++){const w=f[i]+f[j]**2;if(w%2&&w!==h&&!ps.has(h-w))u.add(h-w)}
 const rem=new Map(s.remaining.map(([d,t,w])=>[d,[t,BigInt(w)]])),hints=[];function power(a,e,n){let x=1n;while(e){if(e&1n)x=x*a%n;a=a*a%n;e>>=1n}return x}function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
 for(const d of u){const n=C+BigInt(d);let w=s.wheel.map(x=>BigInt(x[0])).find(l=>n>l&&n%l===0n);if(!w){const [kind,a]=rem.get(String(d))||[];if(!a)throw Error("missing "+d);if(kind==="div"||power(a,n-1n,n)!==1n)w=a;else{let e=n-1n;while(e%2n===0n)e/=2n;let x=power(a,e,n);while(x!==1n){let y=x*x%n;if(y===1n){const g=gcd(x-1n,n);if(g>1n&&g<n)w=g;break}x=y}}}if(!w||!(n%w===0n&&w>1n&&w<n||w>1n&&w<n&&power(w,n-1n,n)!==1n))throw Error("unproved "+d);hints.push([9000+d,String(w)])}
 hints.sort((a,b)=>a[0]-b[0]);const rows=positives.flatMap(x=>x.labels.map(([i,j])=>[x.p,x.h,i,j]));const shortName="TrueProfile"+id;
 return`import ShortProfile

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.${shortName}

private def hint : ℕ → ℕ
${hints.map(([d,w])=>"  | "+d+" => "+w).join("\n")}
  | _ => 0

def profile : ShortProfile.Profile where
  root := ${m}
  labels := [${rows.map(r=>"("+r.join(",")+")").join(",")}]
  hint := hint

theorem checked : ShortProfile.Checked profile := by decide +kernel

theorem complete {h i j n : ℕ} (hh : h=3 ∨ h=11 ∨ h=27) (hi : 1 < i) (hj : 1 < j)
    (prime : n.Prime) (odd : Odd n) (represented : n+Nat.fib i+(Nat.fib j)^2=profile.root^2+h)
    (short : Nat.fib i+(Nat.fib j)^2 < 9000) : (n,h,i,j) ∈ profile.labels :=
  ShortProfile.exact_short_fiber profile checked (by decide +kernel) (by decide +kernel)
    hh hi hj prime odd represented short

theorem positive_labels :
    ∀ q ∈ profile.labels, Odd q.1 ∧ 1 < q.2.2.1 ∧ 1 < q.2.2.2 ∧
      (Odd (Nat.fib q.2.2.1) ∨ Odd (Nat.fib q.2.2.2)) ∧
      q.1+Nat.fib q.2.2.1+(Nat.fib q.2.2.2)^2=profile.root^2+q.2.1 := by
  have finite : profile.labels.all (fun q => decide (ShortProfile.Factual profile.root q)) = true := by decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp finite q hq)

/-- Every listed positive occurrence lies in the original offset and shift range. -/
theorem positive_short_conditions :
    ∀ q ∈ profile.labels, ShortProfile.InOriginalShortRange q := by
  have finite : profile.labels.all (fun q => decide (ShortProfile.InOriginalShortRange q)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp finite q hq)

#print axioms checked
#print axioms complete
#print axioms positive_labels
#print axioms positive_short_conditions

end A154258.${shortName}
`}
module.exports={profileLean};
