const replay = function replay(){
 const P=Array.from({length:19},(_,i)=>2**i);
 const pow=new Set(P);
 const ds=new Set();
 for(let x of P)for(let y of P){if(x!==y)ds.add(Math.abs(x-y));ds.add(x+y)}
 let tested=0, triples=0,both=0,max=0;
 for(let d of ds){if(pow.has(d)||(d&(d-1))===0)continue;
  const cs=[];for(let x of P)for(let v of [x,-x])if(pow.has(Math.abs(v-d)))cs.push(v);
  max=Math.max(max,cs.length);tested++;
  if(cs.length===4)both++;
  for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++)for(let k=j+1;k<cs.length;k++){triples++;let a=cs[i],b=cs[j],c=cs[k];if(![a-b,a-c,b-c].map(Math.abs).some(v=>v>0&&(v&(v-1))===0))throw Error("lacunary triple");}
 }
 // Coefficient comparison identity, integer arithmetic (no irrational approximation).
 let identity=0;
 for(let s1=-5;s1<=5;s1++)for(let s2=-5;s2<=5;s2++)for(let t=-5;t<=5;t++)for(let U=1;U<=5;U++)for(let V=1;V<=5;V++){
  const left=s2*(s1*s1*U+t*t*V)-s1*(s2*s2*U+t*t*V);
  const right=(s1-s2)*(s1*s2*U-t*t*V);if(left!==right)throw Error("rectangle identity");identity++;
 }
 return {positive_powers:P.length,anchor_separations:tested,complete_four_candidate_cases:both,max_candidates:max,triple_checks:triples,rectangle_identity_checks:identity,failures:0};
};
console.log(JSON.stringify(replay(),null,2));
