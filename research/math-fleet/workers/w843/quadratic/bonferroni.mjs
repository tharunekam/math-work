function choose(n,k){if(k>n)return 0n;let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r}
function partial(k,n){let v=0n;for(let j=0;j<=2*k+1;j++)v+=(j%2?-1n:1n)*choose(n,j);return v}
function check(){
 let pointwise=0,windows=0,greatest="0";
 for(let n=0;n<=256;n++)for(let k=0;k<=24;k++){const error=(n===0?1n:0n)-partial(k,n);
 if(error<0n||error>choose(n,2*k+2))throw Error("invalid truncation");pointwise++;if(error>BigInt(greatest))greatest=String(error);}
 const primes=[2,3,5,7,11];let sites=0;
 for(let a2=0;a2<2;a2++)for(let a3=0;a3<3;a3++)for(let a5=0;a5<5;a5++)for(let a7=0;a7<7;a7++)for(let a11=0;a11<11;a11++){
  const a=[a2,a3,a5,a7,a11],mom=Array(7).fill(0n);let survivors=0n;
  for(let n=1;n<=32;n++){const hits=primes.reduce((s,p,i)=>s+Number(n%p===a[i]),0);
   for(let j=0;j<mom.length;j++)mom[j]+=choose(hits,j);
   if(!hits)survivors++;sites++;
   for(let k=0;k<3;k++){let lo=0n;for(let j=0;j<=2*k+1;j++)lo+=(j%2?-1n:1n)*mom[j];
    if(lo>survivors||lo+mom[2*k+2]<survivors)throw Error("incorrect interval count");windows++;}
  }
 }
 return {tested_populations:257,odd_orders:25,pointwise_tests:pointwise,maximum_integer_truncation_error:greatest,
     prime_residue_assignments:2310,site_checks:sites,interval_order_checks:windows};
}
console.log(JSON.stringify(check(),null,2));
