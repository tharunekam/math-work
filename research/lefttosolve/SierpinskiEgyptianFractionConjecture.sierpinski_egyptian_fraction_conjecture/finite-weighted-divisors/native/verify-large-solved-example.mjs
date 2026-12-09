import {createHash} from "node:crypto";
const hash = s => createHash("sha256").update(s,"ascii").digest("hex");

function solvedExample(bound) {
  const composite=new Uint8Array(bound+1), powers=[];
  for(let q=2;q<=bound;q++){
    if(composite[q])continue;
    for(let k=q*q;k<=bound;k+=q)composite[k]=1;
    let n=q;while(n<=Math.floor(bound/q))n*=q;
    powers.push(BigInt(n));
  }
  function product(xs) {
    while(xs.length>1) {
      const next=[];for(let i=0;i<xs.length;i+=2)next.push(i+1<xs.length?xs[i]*xs[i+1]:xs[i]);xs=next;
    }
    return xs[0]||1n;
  }
  const M=product(powers),s=M-2n,d=4n*s+7n,p=(s+2n)*(20n*s+15n)+1n;
  const v=s+1n,e=5n*s+9n,h=v*e-1n,x=v*d,y=h*v*d,z=h*d*p;
  if(!(M%278460n===0n && p%M===1n && p+4n===5n*d*v && 4n*e===5n*d+1n &&
    0n<x && x<y && y<z && 5n*x*y*z===p*(x*y+x*z+y*z) && p<5n*x && 5n*x<=3n*p &&
    x%v===0n && v+p===(5n*x-p)*h && p<=20n*M*M))throw Error("bad explicit width example");
  let widthDivisors=0;
  for(let w=1;5*w<=bound;w++) {
    if(M%BigInt(5*w)!==0n) throw Error("width divisor missing from period");
    widthDivisors++;
  }
  const values={period:M,integer:p,family_width:5n*d,first_denominator:x,second_denominator:y,third_denominator:z};
  return {bound,prime_powers:powers.length,width_divisors_checked:widthDivisors,full_width_exclusion:true,
    construction:"p=M(20M-25)+1, d=4M-1, f=4",values:Object.fromEntries(Object.entries(values).map(([name,n])=>{
      const dec=n.toString();
      return [name,{bits:n.toString(2).length,decimal_digits:dec.length,sha256_of_decimal:hash(dec),
        residue_mod_1000000007:(n%1000000007n).toString()}];
    }))};
}
console.log(JSON.stringify(solvedExample(278460),null,2));
