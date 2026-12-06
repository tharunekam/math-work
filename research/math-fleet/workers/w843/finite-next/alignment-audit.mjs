function alignmentMap(cutoff,length) {
 const primes=Array.from({length:cutoff-1},(_,i)=>i+2).filter(p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true});
 const rows=[];for(let b=0;b<3;b++)for(let c=0;c<5;c++){
   const residues=[0,b,c],sites=Array.from({length},(_,i)=>i+1)
      .filter(n=>residues.every((r,i)=>n%primes[i]!==r));
   rows.push({key:""+b+c,residues,sites});
 }
 function mod(x,p){return (x%p+p)%p;}
 const maps=[];
 for(const from of rows)for(const to of rows)for(const sign of [1,-1]){
   const target=new Set(to.sites);
   const anchor=sign===1 ? from.sites[0] : from.sites[from.sites.length-1];
   for(const destination of to.sites){
     const shift=destination-sign*anchor;
     const move=n=>Math.max(0,sign*n+shift);
     const back=(p,r)=>sign===1?(shift>=0?r+p-mod(shift,p):r-shift):shift+p-r;
     if(!from.sites.every(n=>target.has(move(n))))continue;
     if(from.residues.some((r,i)=>mod(back(primes[i],to.residues[i]),primes[i])!==r))continue;
     let checks=0;
     for(let n=1;n<=length;n++){
       if(from.residues.some((r,i)=>n%primes[i]===r))continue;
       if(move(n)<1||move(n)>length)throw Error("range alignment");
       for(const p of primes){
         if(n%p!==mod(back(p,move(n)%p),p))throw Error("residue alignment");
         checks++;
       }
     }
     maps.push({source:from.key,target:to.key,sign,shift,checks});break;
   }
 }
 const universe=1<<rows.length;
 const sets=rows.map(x=>maps.filter(m=>m.source===x.key).reduce((s,m)=>s|(1<<rows.findIndex(z=>z.key===m.target)),0));
 const best=new Array(universe);best[0]=[];
 rows.forEach((row,i)=>{for(let k=universe-1;k>=0;k--){if(!best[k])continue;const union=k|sets[i],v=[...best[k],row.key];
 if(!best[union]||v.length<best[union].length)best[union]=v;}});
 const reps=best[universe-1];const selected=rows.filter(x=>!reps.includes(x.key)).map(x=>maps.find(m=>m.target===x.key&&reps.includes(m.source)));
 return {cutoff,length,representatives:reps,translations:selected,profiles:rows.length,
   all_candidate_alignments:maps.length,verified_residue_identities:selected.reduce((n,m)=>n+m.checks,0)};
}

console.log(JSON.stringify([[101,264],[103,282],[107,300],[109,312]].map(([cutoff,length])=>alignmentMap(cutoff,length)),null,2));
