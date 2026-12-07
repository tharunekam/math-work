const totals={triples:0,controlBranches:[0,0,0]};
for(let den of [7,11,17])for(let j=0;j<=2*den;j++)for(let w=0;w<=3*den;w++)for(let beta=0;beta<=3*den;beta++){
 const J=BigInt(j),W=BigInt(w),B=BigInt(beta);if(J>W||J*J>B*W)continue;
 for(let a=0;a<=9;a++)for(let c=1;c<=8;c++){const A=BigInt(a),C=BigInt(c),x=A*J-C*W;
 let k;if(C>=A){k=0;if(x>0n)throw Error("cap regime");}else if(2n*C>=A){k=1;if(x>(A-C)*B)throw Error("intersection regime");}else{k=2;if(4n*C*x>A*A*B)throw Error("quadratic regime");}
 totals.triples++;totals.controlBranches[k]++;}}
console.log(JSON.stringify(totals,null,2));
