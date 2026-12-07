import {readFileSync} from "node:fs";

function solution(rows){
  const pairs=new Map();
  for(const w of rows){
    for(const [p,r] of [[w.p,w.i*w.n],[w.q,w.j*w.n],[w.s,w.k*w.n]]){
      if(pairs.has(p) && pairs.get(p)!==r)throw Error('inconsistent rank: '+p);
      pairs.set(p,r);
    }
  }
  const cut=[11];
  for(let p=13;cut.at(-1)**2<=Math.max(...pairs.keys());p+=2){
    let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}
    if(ok)cut.push(p);
  }
  const out=['import PrimeRank','import PrimePrefix','','namespace A257926Finite.Legendre','',
    'open OMA.S_oeis_a257926','','private def smallPi (n : ℕ) : ℕ := primePrefix (n+1)','',
    'private theorem smallPi_correct (n : ℕ) (h : n < 200000) : smallPi n = n.primeCounting := by',
    '  exact (primePrefix_correct (n := n+1) (by omega)).symm','',
    'set_option maxRecDepth 32768','set_option maxHeartbeats 0',''];
  for(const [p,r] of [...pairs].sort((a,b)=>a[0]-b[0])){
    out.push('private theorem ranked_'+p+' : prime '+r+' = '+p+' := by');
    if(p<200000)out.push('  apply prime_at_of_count (by decide +kernel)',
      '  exact (primePrefix_correct (n := '+p+') (by decide)).trans (by decide +kernel)','');
    else{
      const i=cut.findIndex(q=>q*q>p)-1;
      if(i<0||p>=cut[i+1]**2)throw Error('large prime cutoff for '+p);
      out.push('  exact at_large smallPi_correct '+i+' '+p+' '+r,
        '    (by decide +kernel) (by decide +kernel) (by decide +kernel)','');
    }
  }
  out.push('/-- The 86 positive indices from the accepted finite reduction. -/',
    'theorem solution86 : OMA.R_oeis_a257926_R1.H1 := by','  intro n hn hm','  interval_cases n');
  for(const {n,k,i,j,p,q,s} of rows){
    out.push('  · refine ⟨'+k+', '+i+', '+j+', by decide, by decide, by decide, ?_⟩',
      '    change prime '+(k*n)+' + 2 = prime '+(i*n)+' * prime '+(j*n),
      '    rw [ranked_'+s+', ranked_'+p+', ranked_'+q+']');
  }
  out.push('','end A257926Finite.Legendre','',
    'theorem OMA.solution : OMA.R_oeis_a257926_R1.H1 := A257926Finite.Legendre.solution86','');
  return out.join('\n');
}
const rows=JSON.parse(readFileSync(new URL("../search/witnesses.json", import.meta.url),"utf8"));
process.stdout.write(solution(rows));
