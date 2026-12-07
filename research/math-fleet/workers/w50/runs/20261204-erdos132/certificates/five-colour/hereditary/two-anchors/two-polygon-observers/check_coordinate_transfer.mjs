// Evaluate the independently derived physical model over rational t using common integer denominators.
export function validate(){
 let triples=0,checks=0;
 for(const hex of [false,true])for(const [aa,bb] of [[0,1],[1,2],[2,7],[-3,8],[5,11]]){
  const a=BigInt(aa),b=BigInt(bb),s=hex?3n:1n,c=hex?12n:4n,base=hex?2n:1n;
  const q=b*b+s*a*a,ax=b*b-s*a*a,ay=2n*a*b,S=c*q;
  const basePts=hex?[[2,0],[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]]:[[1,0],[0,1],[-1,0],[0,-1]];
  const rootPts=basePts.map(([u,v])=>[BigInt(u)*q,BigInt(v)*q]);
  const orbit=basePts.map(([u,v])=>[BigInt(u)*ax-s*BigInt(v)*ay,BigInt(u)*ay+BigInt(v)*ax]);
  const old=hex?[q,3n*q,4n*q,...orbit.map(([u])=>2n*q-u)]:[2n*q,4n*q,2n*q+2n*ax,2n*q-2n*ax,2n*q+2n*ay,2n*q-2n*ay];
  const pts=[...rootPts,...orbit];const D=base*q;
  for(const [u,v] of pts)if(u*u+s*v*v!==D*D)throw Error('vertex escaped its circle');
  for(let i=0;i<old.length;i++)for(let j=0;j<old.length;j++)for(let k=0;k<old.length;k++){
   triples++;
   const X=(hex?3n:1n)*(old[j]-old[i]),Y=hex?old[j]+3n*old[i]-4n*old[k]:old[i]+old[j]-2n*old[k];
   const direct=([u,v])=>{let dx=D*X-u*S,dy=D*Y-v*S;return dx*dx+s*dy*dy;};
   const orig=direct(pts[0])-D*D*c*c*q*old[i];
   const opposite=hex?3:2;
   if(direct(pts[opposite])-D*D*c*c*q*old[j]!==orig||direct(pts[1])-D*D*c*c*q*old[k]!==orig)throw Error('trilateration failed');
   for(const [u,v] of pts)for(const l of old){
    const predicted=X*X+s*Y*Y+S*S-(2n*c/base)*(X*u+s*Y*v)-c*c*q*l;
    const directEq=direct([u,v])-D*D*c*c*q*l;
    if(D*D*predicted!==directEq)throw Error('squared distance failed');
    checks++;
   }
  }
 }
 return {rational_parameters_per_polygon:5,normalized_label_triples:triples,individual_distance_equations:checks};
}
if(typeof process!=="undefined"&&process.argv[1]?.endsWith("check_coordinate_transfer.mjs"))console.log(JSON.stringify(validate()));
