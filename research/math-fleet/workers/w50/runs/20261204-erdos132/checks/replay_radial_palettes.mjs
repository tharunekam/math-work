function checkRadialPalettes() {
  const line=[0,1,2,3,4,5,6,7],sets=Array.from({length:1<<line.length},
    (_,mask)=>line.filter(a=>mask&(1<<a)));
  let pairs=0,crossEdges=0,commonPairs=0,actualSignatureClasses=0,maxExcess=0;
  for(const P of sets)for(const Q of sets){
    const common=P.filter(x=>Q.includes(x)).length;
    const keys=new Set(), sums=new Set(), unordered=new Set();
    for(const a of P)for(const b of Q){
      keys.add((a*a+b*b)+','+(a*b)); sums.add((a+b)+','+(a*b));
      unordered.add(Math.min(a,b)+','+Math.max(a,b));
    }
    const predicted=P.length*Q.length-common*(common-1)/2;
    if(keys.size!==predicted||unordered.size!==predicted||sums.size!==predicted)
      throw Error('radial count mismatch');
    pairs++;crossEdges+=P.length*Q.length;commonPairs+=common*(common-1)/2;
    actualSignatureClasses+=keys.size;maxExcess=Math.max(maxExcess,keys.size-predicted);
  }
  return {radial_levels:line,template_pairs:pairs,cross_edges:crossEdges,
    corrections_from_shared_level_pairs:commonPairs,
    distinct_signature_classes:actualSignatureClasses,
    maximum_difference_between_predicted_and_actual:maxExcess};
}
console.log(JSON.stringify(checkRadialPalettes(),null,2));
