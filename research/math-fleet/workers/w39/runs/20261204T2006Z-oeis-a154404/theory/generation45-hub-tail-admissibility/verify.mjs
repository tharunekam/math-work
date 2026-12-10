function verify(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 check(4n**7n>=5n**6n,"totient base");
 check(1619n**10n<2n**7n*1000n**10n,"Binet base");
 check(1619n**2n>1619n*1000n+1000n**2n,"golden ratio bound");
 check(8n**35n*2n**153n>=9n**35n*17n**35n,"t=17");
 check(18n**35n<2n**9n*17n**35n,"inductive ratio");
 check(2n**102n>30n**7n,"V>30");
 for(let t=17n;t<=256n;t++)check(8n**35n*2n**(9n*t)>=9n**35n*t**35n,"t "+t);
 for(let d=2n;d<=128n;d++)check(d**(d-1n)<3n*(d-1n)**(d-1n),"cavity "+d);
 const rows=[];
 for(const B of [4n,8n])for(const d of [1n,5n,25n,125n]){
  const v=d===1n?1n:d-d/5n;
  for(let D=0n;D<=8n;D++){
   let t=D===0n?(B*v+2n)/3n:D===1n?(2n*B*v+2n)/3n:B*D*v;
   if(t<17n)t=17n;
   if(D===0n)check(B*v<=3n*t,"isolated");
   else if(D===1n)check(2n*B*v<=3n*t,"edge");
   else check(B*v*D**D<=3n*t*(D-1n)**(D-1n),"cavity threshold");
   rows.push([Number(B),Number(d),Number(D),Number(t)]);
  }
 }
 check(5n*2n**30n>=2n**32n,"core6 cycle example");
 check(5n*2n**62n>=2n**64n,"core12 cycle example");
 return JSON.stringify({status:"PASS",base_inequalities:6,logarithm_rows:240,degree_rows:127,threshold_rows:rows.length,examples:2,rows},null,2)+"\n";
}
console.log(verify().trimEnd());
