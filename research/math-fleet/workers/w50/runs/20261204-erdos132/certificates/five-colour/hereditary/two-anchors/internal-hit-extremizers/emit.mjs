export function make(m,a,b,pairs) {
  const trim=v=>{while(v.length&&v.at(-1)===0n)v.pop();return v;};
  const add=(a,b,sign=1n)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+sign*(b[i]??0n)));
  const sub=(a,b)=>add(a,b,-1n),mul=(a,b)=>{if(!a.length||!b.length)return [];const v=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];return trim(v);};
  function div(a,b){if(b.at(-1)!==1n)throw Error("division must be monic");a=a.slice();const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){const i=a.length-b.length;q[i]=a.at(-1);for(let j=0;j<b.length;j++)a[j+i]-=q[i]*b[j];trim(a);}return [trim(q),a];}
  function quotient(a,b){const [q,rem]=div(a,b);if(rem.length)throw Error("polynomial division was not exact");return q;}
  const one=[1n],z=j=>[...Array(j).fill(0n),1n],xminus=j=>sub(z(j),one),phi=[];
  for(let j=1;j<=m;j++)if(m%j===0){let v=xminus(j);for(let k=1;k<j;k++)if(j%k===0)v=quotient(v,phi[k]);phi[j]=v;}
  const F=phi[m],reduce=p=>div(p,F)[1];
  const primes=[];for(let p=2;p<=m;p++)if(m%p===0&&!Array.from({length:p-2},(_,j)=>j+2).some(j=>p%j===0))primes.push(p);
  const factors=primes.map(p=>m/p),product=factors.map(xminus).reduce(mul,one),basisQ=quotient(mul(F,product),xminus(m));
  const coefs=p=>p.map((c,i)=>c===0n?null:(i===0?"("+c+":ℂ)":(c===1n?"":("("+c+":ℂ)*"))+(i===1?"z":("z^"+i)))).filter(Boolean).join("+")||"0";
  const e=p=>"("+coefs(p)+")",powers=j=>z((m-j)%m);
  const X=sub(add(one,z(a)),z(b)),Y=sub(add(one,z(m-a)),z(m-b)),S=mul(X,Y),inverse=[];
  for(const c of [0n,1n]){
    const pol=sub(S,[c]);let adj=one;
    for(let h=2;h<m;h++)if((function gcd(x,y){return y?gcd(y,x%y):x;})(h,m)===1){
      let aut=[];for(let j=0;j<pol.length;j++)if(pol[j])aut=add(aut,mul([pol[j]],z(h*j%m)));
      adj=reduce(mul(adj,reduce(aut)));
    }
    const end=mul(pol,adj),norm=reduce(end);if(norm.length!==1||!norm[0])throw Error("bad integer determinant");
    inverse.push({val:c,norm:norm[0],adj,q:quotient(sub(end,norm),F)});
  }
  let src="import ExplicitOldSpoke\n\nnamespace Erdos132.ExplicitOldSpoke.Order"+m+"\nopen scoped ComplexConjugate\nopen Erdos132.ExplicitOldSpoke\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
  src+="private theorem relation {z : ℂ} (prim : IsPrimitiveRoot z "+m+") : "+e(F)+"=0 := by\n";
  for(let i=0;i<factors.length;i++)src+="  have nz"+i+" : z^"+factors[i]+"-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))\n";
  const fact=factors.map(j=>"(z^"+j+"-1)").join("*");
  src+="  have ident : "+e(F)+"*("+fact+")=(z^"+m+"-1)*"+e(basisQ)+" := by ring\n  rw [prim.pow_eq_one,sub_self,zero_mul] at ident\n  exact (mul_eq_zero.mp ident).resolve_right (";
  let nonzero="nz0";for(let i=1;i<factors.length;i++)nonzero="mul_ne_zero ("+nonzero+") nz"+i;src+=nonzero+")\n\n";
  src+="theorem witness {z : ℂ} (prim : IsPrimitiveRoot z "+m+") :\n    let p:=1+z^"+a+"-z^"+b+"\n    p≠0 ∧ ‖p‖≠1 ∧ "+pairs.length+"≤(hits "+m+" z p).card := by\n  classical\n  let p : ℂ:=1+z^"+a+"-z^"+b+"\n  let q : ℂ:=1+z^"+(m-a)+"-z^"+(m-b)+"\n  change p≠0 ∧ ‖p‖≠1 ∧ "+pairs.length+"≤(hits "+m+" z p).card\n  have van:=relation prim\n  have barred : conj p=q := by\n    dsimp only [p,q]\n    rw [map_sub,map_add,map_one,conjugate (by decide) prim "+a+" (by decide),conjugate (by decide) prim "+b+" (by decide)]\n";
  for(let i=0;i<2;i++){const o=inverse[i];src+="  have good"+i+" : p*q≠"+i+" := by\n    have identity : (p*q-"+i+")*"+e(o.adj)+"-("+o.norm+":ℂ)="+e(o.q)+"*"+e(F)+" := by dsimp only [p,q];ring\n    intro bad\n    rw [bad,sub_self,zero_mul,van,mul_zero] at identity\n    norm_num at identity\n";}
  src+="  obtain ⟨pn,off⟩:=admissible barred good0 good1\n  refine ⟨pn,off,?_⟩\n";
  for(const [i,k] of pairs){
    const rhs=mul(sub(one,z(k)),sub(one,z(m-k)));
    const lhs=mul(sub(X,z(i)),sub(Y,z(m-i)));
    const Q=quotient(sub(lhs,rhs),F);
    src+="  have hit"+i+" : "+i+"∈hits "+m+" z p := by\n    apply member (e:="+k+") (by decide) (by decide) (by decide)\n    apply equal_distance (by decide) prim barred "+i+" "+k+" (by decide) (by decide)\n    dsimp only [p,q]\n    change (1+z^"+a+"-z^"+b+"-z^"+i+")*(1+z^"+(m-a)+"-z^"+(m-b)+"-z^"+(m-i)+")=(1-z^"+k+")*(1-z^"+(m-k)+")\n    linear_combination "+e(Q)+"*van\n";
  }
  src+="  let S : Finset ℕ:={"+pairs.map(v=>v[0]).join(",")+"}\n  have count : S.card="+pairs.length+" := by decide +kernel\n  have sub : S⊆hits "+m+" z p := by\n    intro j hj\n    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj\n    rcases hj with "+pairs.map(_=>"rfl").join("|")+"\n"+pairs.map(([i])=>"    · exact hit"+i).join("\n")+"\n  exact count ▸ Finset.card_le_card sub\n\nend Erdos132.ExplicitOldSpoke.Order"+m+"\n#print axioms Erdos132.ExplicitOldSpoke.Order"+m+".witness\n";
  return src;
}