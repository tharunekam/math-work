function foldedRow(j,ell,L,C,delta,Z) {
  const J=BigInt(j),v=BigInt(Z),l=BigInt(L),c=BigInt(C),gap=J*J-c*v;
  if(gap<=0n) return {reason:"nonpositive gap"};
  const maxU=(2n*v)/J;
  for(let u=1n;u<=maxU;u++){
    const required=2n*BigInt(ell-1-delta)-2n*l*u;
    const off=required<=l?1n:(required+l-1n)/l;
    const t=2n*J*v-J*J*u, e=v*(2n*J+c*(off-1n))-J*J*off;
    if(t>=0n&&e>=0n&&u*off*gap*gap<=t*e) return {unit:Number(u),outside:Number(off)};
  }
  return null;
}
function foldedThreshold(j,ell,L,C,delta) {
  let lo=0,hi=Number((BigInt(j)**2n+BigInt(C)-1n)/BigInt(C));
  while(lo+1<hi){const mid=Math.floor((lo+hi)/2);
    if(foldedRow(j,ell,L,C,delta,mid))hi=mid;else lo=mid;}
  return {j,ell,L,C,delta,max_Z_excluded:lo,first_Z_possible:hi,
    last_n:2*hi-3,first_possible_chart:foldedRow(j,ell,L,C,delta,hi)};
}
const cases = [[23,11,4,8,0],[23,22,4,8,0],[101,50,4,8,0],[101,50,22,44,2],[101,100,4,8,0],[101,100,22,44,2],[1009,504,4,8,0],[1009,504,22,44,2],[1009,1008,4,8,0],[1009,1008,22,44,2]];
console.log(JSON.stringify(cases.map(row=>foldedThreshold(...row)),null,2));
