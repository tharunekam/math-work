// Exact rational rank-bin obstruction. Run with Node.js and no packages.
const A=65n, B=64n, J=2048n, M=160n, E=664n;
const a=A**4n-B**4n,c=A**12n-B**12n;
const offset=d=>d<2n?4n:d<5n?3n:d<9n?2n:1n;
let Z=0n;
for(let d=0n;d<=M;d++){
  const s=offset(d);
  if(A**(12n*(s+d))<B**(12n*s)*(A**(12n*d)+B**(12n*d)))throw Error('sum threshold');
  const x=4n*d+6n*s,y=2n*d+6n*s;
  if(x>E||y>E||J<=d+s)throw Error('unsafe geometric exponent');
  Z+=(d===0n?1n:2n)*(J-d-s)*(B**x*A**(E-x)+B**y*A**(E-y));
}
const lhs=a**4n*Z**2n;
const rhs=A**(2n*E)*(8n*J*a+16n*A**4n)*(J*c+2n*A**12n);
if(100n*lhs<=107n*rhs)throw Error('107/100 separation failed');
if(106n*1001n**3n>107n*1000n**3n)throw Error('rank-window persistence failed');
if(B**4n<A**3n)throw Error('smoothing error majorant failed');
const margin=(lhs-rhs)*1000000n/rhs;
console.log(JSON.stringify({rank_ratio:[String(A),String(B)],rank_bins:String(J),maximum_offset:String(M),
  common_power:String(E),offset_certificate:true,integer_horizon:"65^8192",finite_shell_cap:[107,100],persistent_cap:[106,100],geometric_terms:161,
  separation_left_bitlength:lhs.toString(2).length,relative_margin_parts_per_million:String(margin)},null,2));
