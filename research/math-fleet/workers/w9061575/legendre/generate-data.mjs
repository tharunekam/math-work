function dataLean(){
  const cutoffs=[11], limit=258678281;
  function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
  for(let q=13;cutoffs.at(-1)**2<=limit;q+=2)if(prime(q))cutoffs.push(q);
  const wheel=[0];for(let i=1;i<=2310;i++)wheel.push(wheel.at(-1)+Number([2,3,5,7,11].every(p=>i%p)));
  const out=['import Check','','namespace A257926Finite.Legendre',''];
  // Every page fits a modest literal. Binary search keeps kernel readback logarithmic.
  function table(name,rows,width){
    const pages=[];
    for(let i=0;i<rows.length;i+=64){
      let bits=0n;rows.slice(i,i+64).forEach((x,j)=>{bits|=BigInt(x)<<BigInt(j*width)});
      pages.push('0x'+bits.toString(16));
    }
    function tree(lo,hi,indent){if(hi===lo+1)return indent+pages[lo];let mid=(lo+hi)>>1;
      return indent+'if k < '+mid+' then\n'+tree(lo,mid,indent+'  ')+'\n'+indent+'else\n'+tree(mid,hi,indent+'  ');}
    out.push('private def '+name+'Page (k : ℕ) : ℕ :=',tree(0,pages.length,'  '),'',
      'def '+name+' (n : ℕ) : ℕ := ('+name+'Page (n/64) >>> ('+width+'*(n%64))) % '+(2**width),'');
  }
  table('cutoff',cutoffs,14);table('wheelSmall',wheel,9);
  out.push('private def gapOK (a : ℕ) : Bool := decide (Gap (cutoff a) (cutoff (a+1)))','',
    'private def wheelOK (a : ℕ) : Bool := decide',
    '  (wheelSmall (a+1) = wheelSmall a + if Good 11 (a+1) then 1 else 0)','');
  function receipt(name,length,block){
    const nodes=[];for(let lo=0;lo<length;lo+=block){
      const size=Math.min(length-lo,block), fact=name+'_'+lo+'_'+size;
      out.push('set_option maxRecDepth 16000 in','set_option maxHeartbeats 0 in',
        'private theorem '+fact+' : allOK '+name+' '+size+' '+lo+' = true := by decide +kernel','');
      nodes.push({lo,size,fact});
    }
    function join(v){if(v.length===1)return v[0];const m=v.length>>1,a=join(v.slice(0,m)),b=join(v.slice(m));
      const size=a.size+b.size,fact=name+'_'+a.lo+'_'+size;
      out.push('private theorem '+fact+' : allOK '+name+' '+size+' '+a.lo+' = true :=',
        '  joinOK '+a.size+' '+b.size+' '+a.lo+' '+a.fact+' '+b.fact,'');
      return {lo:a.lo,size,fact};
    }
    return join(nodes).fact;
  }
  const gb=receipt('gapOK',cutoffs.length-1,96),wb=receipt('wheelOK',2310,128);
  out.push('theorem cutoff_next (a : ℕ) (h : a < '+(cutoffs.length-1)+') : Next (cutoff a) (cutoff (a+1)) := by',
    '  apply next_of_gap','  exact of_decide_eq_true (getOK '+(cutoffs.length-1)+' 0 a (Nat.zero_le _) (by simpa using h) '+gb+')','',
    'theorem wheelSmall_correct (r : ℕ) (hr : r ≤ 2310) : phi r 11 = wheelSmall r := by','  induction r with',
    '  | zero =>','    have he : wheelSmall 0 = 0 := by decide +kernel','    simpa [phi, roughSet] using he.symm',
    '  | succ r ih =>','    have ht : wheelSmall (r+1) = wheelSmall r + if Good 11 (r+1) then 1 else 0 :=',
    '      of_decide_eq_true (getOK 2310 0 r (Nat.zero_le _) (by omega) '+wb+')',
    '    rw [phi_succ, ih (by omega), ht]','',
    'def wheel (x : ℕ) : ℕ := wheelSmall (x % 2310) + (x / 2310) * 480','',
    'theorem wheel_correct (x : ℕ) : wheel x = phi x (cutoff 0) := by',
    '  have h0 : cutoff 0 = 11 := by decide +kernel',
    '  have hN : wheelSmall 2310 = 480 := by decide +kernel',
    '  have hr := wheelSmall_correct (x % 2310) (by omega)',
    '  have hb := phi_blocks wheel_divisors (x%2310) (x/2310)',
    '  have hw := wheelSmall_correct 2310 (by decide)',
    '  rw [hN] at hw','  rw [hr, hw] at hb',
    '  have he : x%2310 + x/2310*2310 = x := by omega',
    '  rw [he] at hb','  rw [h0]','  exact hb.symm','',
    'end A257926Finite.Legendre','');
  return out.join('\n');
}
process.stdout.write(dataLean());
