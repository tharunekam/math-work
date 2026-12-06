"use strict";
const {trimDonor}=require("./trim_donor.cjs");

// Round each required square-root cutoff up to a multiple of 512.
// Each literal prime slab occurs once; per-segment reductions refer to an
// already certified prefix instead of traversing the master filter again.
function compactCandidate(whole,intervals) {
  const top=intervals.Y,base=whole.indexOf("section\nnamespace H2Seg\n");
  const marker=whole.indexOf("/-!\n# Simultaneous exact ranks"),stop=whole.lastIndexOf("end\n",marker)+4;
  if(base<0||marker<0||stop<=base)throw Error("Unexpected donor boundaries");
  const roots=["H1P2E.Fc_exact","H1P2E.ecnt_spec","H2Query.cnt_split","H2TargetRank.pi_from_fc",
    "H2TargetRank.primeCount_list","H2WheelF.filt_ok","H2TargetOrd.primes_ok"];
  const trimmed=trimDonor(whole.slice(base,stop),roots);
  const segments=intervals.segments.map(s=>{
    const cut=s.A?Math.min(top,512*Math.ceil((Math.floor(Math.sqrt(2*(s.A+s.S)))+1)/512)):top;
    if(cut!==top&&!(cut<=top&&top<=2*s.A+1&&2*(s.A+s.S)<cut*cut))throw Error("Wrong prime cutoff");
    return {...s,cut};
  });
  const cuts=[...new Set(segments.map(s=>s.cut))].sort((a,b)=>a-b);
  const sieve=new Uint8Array(top),ps=[];
  for(let i=2;i<top;i++)if(!sieve[i]){ps.push(i);for(let j=i*i;j<top;j+=i)sieve[j]=1;}
  const opt="set_option maxRecDepth 250000 in\n",lines=["namespace ForwardRanks854.Bands","open H2Masks H2WheelF H2TargetOrd",""];
  let previous=0;
  for(const k of cuts){
    const values=ps.filter(p=>p>=previous&&p<k);
    if(!values.length)throw Error("Empty prime slab");
    lines.push(opt+"def p"+k+" : List ℕ := "+"["+values.reverse().join(",")+"]"+(previous?" ++ p"+previous:""),"");
    previous=k;
  }
  lines.push(opt+"theorem ok"+top+" : PrimeList "+(top-1)+" p"+top+" := by",
    "  rw [show p"+top+" = (primes "+(top-1)+").reverse from by decide +kernel]",
    "  have h : PrimeList "+(top-1)+" (primes "+(top-1)+") := primes_ok (by decide) (by decide)",
    "  refine ⟨?_, ?_⟩", "  · simpa using h.nodup", "  · intro p", "    simpa using h.mem p","");
  for(const k of cuts.filter(k=>k!==top))lines.push(opt+"theorem ok"+k+" : PrimeList "+(k-1)+" p"+k+" := by",
    "  rw [show p"+k+" = filt "+k+" p"+top+" from by decide +kernel]",
    "  exact filt_ok (k := "+k+") ok"+top+" (by decide) (by decide)","");
  lines.push("end ForwardRanks854.Bands","");
  const band=lines.join("\n")+"\n";
  let tail=whole.slice(stop);
  function replaceOne(s,old,fresh){
    if(s.split(old).length!==2)throw Error("Unexpected match count: "+old.slice(0,60));
    return s.replace(old,()=>fresh);
  }
  tail=replaceOne(tail,"namespace ForwardRanks854.Table",band+"\nnamespace ForwardRanks854.Table");
  tail=replaceOne(tail,"open ForwardRanks854 H2SegT H2WheelF","open ForwardRanks854 H2SegT H2Masks ForwardRanks854.Bands");
  tail=replaceOne(tail,"(rows : List (ℕ × ℕ))\n    (bounds : 3 ≤ k", "(rows : List (ℕ × ℕ)) {PL : List ℕ}\n    (primes : PrimeList (k-1) PL)\n    (bounds : 3 ≤ k");
  tail=replaceOne(tail,"(segTab A S (filt k H2FL.FL))","(segTab A S PL)");
  const originalTransfer = "  verify_correct (H2FL.okF (by omega) bounds.2.1) bounds.1 bounds.2.2.2\n    bounds.2.2.1 rows start ok";
  const explicitTransfer = "  verify_correct (k := k) (o := 0) (c := c)\n    (H2FL.okF (k := k) (by omega) bounds.2.1) bounds.1 bounds.2.2.2\n    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok";
  const compactTransfer = "  verify_correct (o := 0) (c := c) primes bounds.1 bounds.2.2.2\n    bounds.2.2.1 rows (by simpa only [Nat.add_zero] using start) ok";
  tail=replaceOne(tail,tail.includes(explicitTransfer)?explicitTransfer:originalTransfer,compactTransfer);
  tail=replaceOne(tail,"(H2TargetRank.primeCount_list (H2FL.okF (k := 24301) (by decide) (by decide)))",
    "(H2TargetRank.primeCount_list ok"+top+")");
  let blocks=0;
  tail=tail.replace(/:= certifyBlock (\d+) (\d+) (\d+) (\d+) r(\d+) \(by decide\)/g,(_,A,S,k,c,i)=>{
    const row=segments[Number(i)],old=intervals.segments[Number(i)];
    if(!row||row.A!==Number(A)||row.S!==Number(S)||old.cut!==Number(k)||row.start!==Number(c))throw Error("Bad table row "+i);
    blocks++;
    return ":= certifyBlock "+A+" "+S+" "+row.cut+" "+c+" r"+i+" ok"+row.cut+" (by decide)";
  });
  if(blocks!==segments.length||tail.includes("H2FL."))throw Error("Incomplete conversion");
  return {source:whole.slice(0,base)+trimmed.source+tail,donor:trimmed.source,band,kept:trimmed.kept,
    removed:trimmed.removed,roots,cuts,segments,
    oldPrimeApplications:intervals.segments.reduce((v,s)=>v+ps.filter(p=>p%2&&p<s.cut).length,0),
    newPrimeApplications:segments.reduce((v,s)=>v+ps.filter(p=>p%2&&p<s.cut).length,0)};
}
module.exports={compactCandidate};