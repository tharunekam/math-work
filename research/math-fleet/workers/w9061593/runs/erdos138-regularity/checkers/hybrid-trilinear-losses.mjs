// Binary loss ledger. All quantities are integers bounding base-two logarithms.
const Z=n=>1n<<BigInt(n);
const fail=x=>{throw Error(x)};
let cases=0,worstB=0n;
for(let x=1n;x<=256n;x++){
 const x4=x**4n,x5=x**5n,x10=x**10n,J=Z(180)*x5,s=J;
 const r=Z(26)*x+3n,k=r+3n,M=Z(20)*r*r*k*k;
 if(M>Z(134)*x4)fail('common probe count');
 if(128n*(M*Z(26)*x+3n)>J)fail('Chang rank');
 if(4096n*68n*x+2n*M*Z(26)*x+8n>s)fail('mixture visibility');
 let g=J;for(let i=0;i<2;i++)g=Z(12)*(J*s+g+1n);
 if(g>Z(390)*x10)fail('two vector passes');
 let b=3n*(Z(31)*(g+1n)+Z(27)*x)+1n;
 let width=Z(60)*(g+1n)+Z(20)*x10;
 for(let i=0;i<3;i++){const y=b+12n;width+=Z(60)*y;
   if(Z(62)*y>Z(612)*x10)fail('residual hypothesis');
   b+=Z(31)*y+2n;
 }
 if(width>Z(615)*x10||b>Z(535)*x10)fail('final budget');
 if(b>worstB)worstB=b;cases++;
}
console.log(JSON.stringify({cases,largest_checked_density_log_bits:worstB.toString(2).length}));