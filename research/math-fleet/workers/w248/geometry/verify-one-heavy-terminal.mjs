import assert from 'node:assert/strict';

function rowChecks(){
 const gcd=(a,b)=>b?gcd(b,a%b):a,report={levels:0,unitSheets:0,rows:0,subsetSizes:0};
 for(let n=13;n<=49;n+=2){
  report.levels++;
  const mod=x=>(x%n+n)%n;
  for(let c=1;c<n;c++)if(gcd(c,n)===1){
   report.unitSheets++;
   let inv=1;while(mod(c*inv)!==1)inv++;
   const K=new Set([0,c,mod(-c)]),E=new Set([...K,...[...K].map(z=>mod(inv+z))]);
   for(let a=0;a<n;a++){
    report.rows++;
    const weights=[];
    for(let d=0;d<n;d++){
     const b=mod((a*d-1)*inv);
     weights.push(Number(!K.has(a)&&!K.has(b))-Number(d===c||d===mod(-c)));
    }
    weights.sort((x,y)=>x-y);let sum=0;
    for(let m=1;m<=n;m++){
     report.subsetSizes++;sum+=weights[m-1];const net=Math.min(2,n-m)+sum;
     if(!E.has(a)&&net<1)throw Error("spare");
     if(!K.has(a)&&m>=n-1&&net<1)throw Error("dense row");
     if((!K.has(a)||m<=n-2)&&net<0)throw Error("deficit");
     if(net< -2)throw Error("two");
    }
   }
  }
 }
 return report;
}
const result=rowChecks();
assert.deepEqual(result,{"levels":19,"unitSheets":482,"rows":16890,"subsetSizes":642802});
console.log(JSON.stringify(result));
