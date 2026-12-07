/** Exact finite upper bound by cyclic slices of the five-cycle cube. */
function cubeCensus() {
  const equalOrAdjacent = (a,b) => a===b || (a+1)%5===b || (b+1)%5===a;
  const neighborhood = Array.from({length:25},(_,i) => {
    let mask=0;
    for(let j=0;j<25;j++) if(equalOrAdjacent(i%5,j%5)&&
      equalOrAdjacent(Math.floor(i/5),Math.floor(j/5))) mask |= 1<<j;
    return mask;
  });
  const independent=[];
  function extend(first,mask,blocked,size) {
    independent.push({mask,blocked,size});
    for(let i=first;i<25;i++) if(!(blocked&(1<<i)))
      extend(i+1,mask|(1<<i),blocked|neighborhood[i],size+1);
  }
  extend(0,0,0,0);
  const counts=Array(6).fill(0), upperByCentralMaximum=Array(6).fill(0);
  let pairs=0, relevant=0, tested=0;
  for(const center of independent) {
    counts[center.size]++;
    // A central slice of maximum size at most two gives total at most ten.
    if(center.size<=2) {upperByCentralMaximum[center.size]=5*center.size;continue;}
    const sides=independent.filter(x=>x.size<=center.size&&!(center.blocked&x.mask));
    for(const left of sides) for(const right of sides) {
      pairs++;
      const subtotal=center.size+left.size+right.size;
      if(subtotal+5<=10) {
        upperByCentralMaximum[center.size]=Math.max(upperByCentralMaximum[center.size],subtotal+5);
        continue;
      }
      relevant++;
      // The other two slices are adjacent, hence their disjoint union U is independent.
      // A vertex forbidden by both exterior slices cannot belong to U.
      for(const union of independent) {
        if(subtotal+union.size<=10) continue;
        tested++;
        if(!(union.mask&left.blocked&right.blocked))
          throw Error("counterexample at a central maximum of "+center.size);
      }
      upperByCentralMaximum[center.size]=10;
    }
  }
  return {square_independent_sets_by_size:counts,central_side_pairs:pairs,
    side_pairs_requiring_union_test:relevant,oversize_candidate_unions_checked:tested,
    upper_bound_by_maximal_slice_size:upperByCentralMaximum,proved_upper_bound:10,
    lower_construction:"(i,2i,c) with i modulo five and c in {0,2}",
    paper:"S. H. Badalyan and A. Zh. Mnatsakanyan, DOI 10.46991/PYSUA.2012.46.1.038"};
}
if(typeof process!=="undefined" && process.argv[1])
  process.stdout.write(JSON.stringify(cubeCensus(),null,2)+"\n");
