function cross(){
 const chk=(p)=>{if(!p)throw Error("cross-check failed")};
 function power(a,k){let r=1n;for(let i=0n;i<k;i++)r*=a;return r;}
 chk(power(4n,7n)>=power(5n,6n));
 chk(power(1619n,10n)<128n*power(1000n,10n));
 chk(1619n*619n>1000000n);
 chk(power(2n,102n)>power(30n,7n));
 let lhs=power(8n,35n)*power(2n,153n),rhs=power(9n,35n)*power(17n,35n);
 chk(lhs>=rhs);chk(power(18n,35n)<512n*power(17n,35n));
 for(let t=17n;t<=256n;t++){chk(lhs>=rhs);lhs*=512n;rhs=power(9n*(t+1n),35n);}
 let count=0;
 for(let d=2n;d<=128n;d++){
  let num=1n,den=1n;
  for(let i=1n;i<d;i++){num*=d;den*=d-1n;}
  chk(num<3n*den);count++;
 }
 let rows=0;
 for(const B of [4n,8n])for(const a of [0n,1n,2n,3n])for(let D=0n;D<=8n;D++){
  const v=a===0n?1n:4n*power(5n,a-1n);
  let t=17n;
  while(D===0n?3n*t<B*v:D===1n?3n*t<2n*B*v:t<B*D*v)t++;
  if(D>=2n)chk(B*v*power(D,D)<=3n*t*power(D-1n,D-1n));
  rows++;
 }
 chk(5n*power(32768n,2n)>power(2n,32n));
 chk(5n*power(2147483648n,2n)>power(2n,64n));
 return JSON.stringify({status:"PASS",logarithm_rows:240,degree_rows:count,threshold_rows:rows,examples:2},null,2)+"\n";
}
console.log(cross().trimEnd());
