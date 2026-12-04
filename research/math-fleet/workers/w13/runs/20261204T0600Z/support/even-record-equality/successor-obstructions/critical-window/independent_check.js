function replay(){
 const P=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n];
 let cases=0,primeChecks=0,budgetChecks=0;
 for(let J=1n;J<=120n;J++){
  for(let k=0n;k<29n;k++){
   const N=10n**29n+193n*J+71n*k;
   let baseline=0n,small=0n,R=0n,total=0n;
   for(const p of P){
    let hits=0n;
    for(let d=0n;d<J;d++)if((N-d)%p===0n)hits++;
    // Different implementation: first divisible offset and spacing.
    const rem=N%p;
    const predicted=rem<J?1n+(J-1n-rem)/p:0n;
    if(hits!==predicted||hits<J/p)throw Error("block");
    primeChecks++;
    total+=hits;
    if(p<=J){baseline+=J/p;small+=hits;}
    if(p>2n*J&&hits>0n){if(hits!==1n)throw Error("unique");R++;}
   }
   if(small<baseline||R+baseline>total)throw Error("budget");
   cases++;budgetChecks++;
  }
 }
 return {cases,primeChecks,budgetChecks};
}
