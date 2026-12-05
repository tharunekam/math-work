function choose(n,k) {
  if(n<k) return 0n;
  if(k>n-k) k=n-k;
  let answer=1n;
  for(let i=1n;i<=k;++i) answer=answer*(n-k+i)/i;
  return answer;
}
function firstCross(test) {
  let lo=0n,hi=1n;
  while(!test(hi)) {lo=hi;hi*=2n;}
  while(lo+1n<hi) {const mid=(hi+lo)/2n;if(test(mid)) hi=mid;else lo=mid;}
  return test(lo)?lo:hi;
}
function generate(maxK) {
  const rows=[];
  for(let k=2n;k<=BigInt(maxK);++k) {
    const den=2n**(k*(k-1n)/2n);
    const first=firstCross(n=>2n*choose(n,k)>=den)-1n;
    const n=firstCross(n=>2n*choose(n,k-1n)>=den);
    const bad=2n*choose(n,k);
    const m=n-(bad+den-1n)/den;
    if(2n*choose(first,k)>=den || 2n*choose(first+1n,k)<den ||
      2n*choose(n-1n,k-1n)>den || den>2n*choose(n,k-1n) ||
      m<0n || m>n || bad>(n-m)*den || (n-(m+1n))*den>=bad) throw Error("certificate "+k);
    rows.push({k:Number(k),first_moment_n:String(first),alteration_choice_n:String(n),
      alteration_retained_m:String(m),certified_R_at_least:String(1n+(m>first?m:first))});
  }
  return {range:[2,maxK],first_moment:"largest n with 2 choose(n,k) < 2^choose(k,2)",
    alteration:"maximizes n minus ceil(2 choose(n,k)/2^choose(k,2)); the two neighboring Pascal differences certify the discrete maximum",
    rows};
}
function leanBatch(rows) {
  const header="import ErdosAlterationCertificate\n\nnamespace Erdos77Model.Numeric\n";
  const proofs=rows.map(r=>{
    const k=r.k,first=BigInt(r.first_moment_n),m=BigInt(r.alteration_retained_m);
    const n=r.alteration_choice_n;
    if(m>=first) return "theorem lower_"+k+" : "+m+"<SimpleGraph.diagonalRamsey "+k+" :=\n  alteration_falling "+m+" "+n+" "+k+" (by decide) (by decide) (by decide)\n";
    return "theorem lower_"+k+" : "+first+"<SimpleGraph.diagonalRamsey "+k+" :=\n  first_falling "+first+" "+k+" (by decide) (by decide)\n";
  }).join("\n");
  return header+"\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"+proofs+
    "\nend Erdos77Model.Numeric\n\n"+rows.map(r=>"#print axioms Erdos77Model.Numeric.lower_"+r.k).join("\n")+"\n";
}

const table=generate(128);
if(process.argv[2]==="--lean") {
  const start=Number(process.argv[3]);
  if(!Number.isInteger(start)||start<2||start>128||(start-2)%16!==0) throw Error("expected a shard start 2+16i");
  process.stdout.write(leanBatch(table.rows.slice(start-2,start-2+16)));
} else {
  console.log(JSON.stringify(table,null,2));
}
