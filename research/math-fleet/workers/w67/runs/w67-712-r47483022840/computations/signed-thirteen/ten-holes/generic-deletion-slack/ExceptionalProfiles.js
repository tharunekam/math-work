"use strict";

// Complete integer degree profiles for the thirteen-vertex signed equality.
// The input incidence identities are sum(d)=3F and sum_{j!=i} q_ij=2d_i.
// Inclusion-exclusion and the eleven-point cap imply q_ij<=d_i+d_j-68.
// No group or graph-isomorphism quotient is taken.
function verify() {
  const n=13, mass=161, cap12=124, cap11=93;
  let singles=0, pairs=0, forcedZero=0, forcedSpecial=0;
  const degreeFloor=mass-cap12;
  if (3*mass-n*degreeFloor!==2) throw Error("degree excess");
  for(let a=0;a<n;a++) for(let b=a;b<n;b++) {
    const d=Array.from({length:n},(_,i)=>degreeFloor+Number(a===i)+Number(b===i));
    const cap=(i,j)=>d[i]+d[j]-mass+cap11;
    const slack=d.map((v,i)=>d.reduce((s,_,j)=>s+(i===j?0:cap(i,j)),0)-2*v);
    if (slack.some((v,i)=>v!==9*(d[i]-37)) || slack.reduce((a,b)=>a+b,0)!==18)
      throw Error("row sums");
    if(a===b) {
      if(slack[a]!==18 || slack.some((v,i)=>i!==a && v!==0)) throw Error("lone excess");
      // Symmetry forces every off-diagonal slack in the only positive row to zero.
      singles++;
      continue;
    }
    if(d[a]!==38 || d[b]!==38 || slack[a]!==9 || slack[b]!==9) throw Error("two excesses");
    for(let i=0;i<n;i++) {
      let actual=0;
      for(let j=0;j<n;j++) {
        if(j===i)continue;
        const special=(i===a&&j===b)||(i===b&&j===a);
        const defect=special?9:0, q=cap(i,j)-defect;
        if(special && q!==-1) throw Error("exceptional pair");
        if(i<j) { if(special) forcedSpecial++; else forcedZero++; }
        actual+=q;
      }
      if(actual!==2*d[i]) throw Error("pair incidence");
    }
    pairs++;
  }
  if(singles!==13 || pairs!==78 || forcedZero!==6006 || forcedSpecial!==78) throw Error("coverage");
  return {mass,cap12,cap11,degreeFloor,excess:2,singleExceptionalEliminated:singles,
    labelledPairs:pairs,forcedZeroSlacks:forcedZero,forcedPositiveSlacks:forcedSpecial,
    verticesWithSignedDegree38:2,remainingSignedDegree:37,exceptionalSignedCodegree:-1};
}

if(typeof module!=="undefined" && require.main===module) console.log(JSON.stringify(verify()));
