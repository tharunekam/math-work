// Direct all-integer final comparison for FiniteUnitCubicHorizon.lean.
const A=65n, B=64n, J=2048n, E=664n, D=160n;
const mono=(x,y)=>A**x*B**y;
const K=j=>mono(4n*(J-j),4n*j);
const T=j=>mono(12n*(J-j),12n*j);
const W=j=>mono(j,J-j);
const G=j=>mono(6n*j,6n*(J-j));
const N=K(0n), H=T(J), M=W(J)**4n;
const Q=J*(A**4n-B**4n)*mono(4n*(J-1n),4n*J);
const C=J*(A**12n-B**12n)*mono(12n*(J-1n),12n*J)+2n*mono(12n*J,12n*J);
const factor=(A**4n-B**4n)**2n*mono(8n*J-8n-E,8n*J);
let denominatorCleared=0n, diagonalChecks=0;
for(let d=0n;d<=D;d++){
  const s=d<2n?4n:d<5n?3n:d<9n?2n:1n;
  const x=4n*d+6n*s, y=2n*d+6n*s;
  const part=B**x*A**(E-x)+B**y*A**(E-y);
  const contribution=(d===0n?1n:2n)*(J-d-s)*part;
  denominatorCleared+=contribution;
  const j=(s+J-d-1n)/2n;
  const v=(K(j)-K(j+1n))*(K(j+d)-K(j+d+1n))*(W(j)**2n+W(j+d)**2n)*G(j-s);
  if(v!==factor*part || T(j)+T(j+d)>T(j-s)) throw Error('diagonal '+d);
  diagonalChecks++;
}
const S=factor*denominatorCleared;
const noise=H*H*8n*Q+16n*H*N**3n*M;
const L=(H*S)**2n, R=noise*C;
if(1089n*R>=1000n*L)throw Error('failed cubic cap');
const size=x=>x.toString(2).length;
const receipt={
  rank_low:'64^8192',rank_high:'65^8192',bins:Number(J),
  checked_shift_and_diagonal_offsets:diagonalChecks,
  signal_bits:size(S),quartic_bits:size(Q),test_cost_bits:size(C),
  lower_squared_bits:size(L),noise_times_cost_bits:size(R),
  lower_margin_ppm:Number(1000000n*(L-R)/R),
  improved_shell_cap:{numerator:1089,denominator:1000,verified:true},
  inequalities:['(H*S)^2 > noise*C','1000*(H*S)^2 > 1089*noise*C']
};
console.log(JSON.stringify(receipt,null,2));