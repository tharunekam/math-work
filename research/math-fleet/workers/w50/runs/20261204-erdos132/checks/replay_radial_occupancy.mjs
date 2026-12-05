function verifyOccupancy() {
  const sites=[[1,0],[0,1],[-1,0],[1,1],[-1,1],[2,0],[0,-2],[2,1]];
  const sets=Array.from({length:1<<sites.length},(_,mask)=>sites.filter((a,i)=>mask&(1<<i)));
  const norm=a=>a[0]*a[0]+a[1]*a[1];
  const rows={template_pairs:0,ordered_edges:0,disjoint_palettes:0,improved_over_radial_only:0,
    improved_over_matching_and_unweighted_radial:0,sharp_occupancy_examples:0};
  for(const A of sets) for(const B of sets){
    const P=new Set(A.map(norm)),Q=new Set(B.map(norm)),keys=new Set();
    for(const a of A)for(const b of B){
      keys.add([norm(a)+norm(b),a[0]*b[0]+a[1]*b[1],a[0]*b[1]-a[1]*b[0]].join(','));
    }
    const h=[...P].filter(r=>Q.has(r)).length;
    const mass=Math.max(A.length*Q.size,B.length*P.size);
    const bound=h===0?mass:Math.ceil(mass/2);
    const palette=P.size*Q.size-h*(h-1)/2;
    const matching=A.length&&B.length?Math.max(A.length,B.length):0;
    if(keys.size<bound)throw Error('occupancy bound exceeded the signed classes');
    rows.template_pairs++;rows.ordered_edges+=A.length*B.length;
    rows.disjoint_palettes+=Number(h===0);
    rows.improved_over_radial_only+=Number(bound>palette);
    rows.improved_over_matching_and_unweighted_radial+=Number(bound>Math.max(matching,palette));
    rows.sharp_occupancy_examples+=Number(keys.size===bound);
  }
  return {method:'integer complex dot and determinant coefficients of each ordered edge',sites,...rows};
}
console.log(JSON.stringify(verifyOccupancy(),null,2));
