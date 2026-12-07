// Exact arithmetic. Count fixed labelled final subsets with all death times distinct.
function coverCount(rows,s,m) {
  let a=Array(m+1).fill(0n);a[0]=1n;
  for(const d of [...rows].reverse()) {
    const b=a.map((v,j)=>BigInt(d-s-j)*v+(j?BigInt(j)*a[j-1]:0n));a=b;
  }
  return a[m];
}
function injectionCount(rows,m,fixedDeduction) {
  let c=[1n,...Array(m).fill(0n)];
  for(const d of rows){const w=BigInt(d-fixedDeduction);
    for(let i=m;i>=0;--i)c[i]=w*c[i]+(i?BigInt(i)*c[i-1]:0n);}
  return c[m];
}
function enumerateInjections(rows,s,m){
  let sum=0n, injections=0, low=0n,high=0n;
  function walk(j,alive,used,weight,left,right){
    if(j===rows.length){if(used===m){sum+=weight;low+=left;high+=right;injections++;}return;}
    const d=rows[j];walk(j+1,alive,used,weight*BigInt(d-alive),left*BigInt(d-s-m),right*BigInt(d));
    for(let tag=0;tag<m-used;tag++) walk(j+1,alive-1,used+1,weight,left,right);
  }
  walk(0,s+m,0,1n,1n,1n);return {sum,low,high,injections};
}
let cases=0, identities=0, labelled=0, strict=0;
for(let s=0;s<=3;s++)for(let m=0;m<=5;m++)for(let r=0;r<=6;r++)for(let shift=0;shift<3;shift++){
 const rows=Array.from({length:r},(_,i)=>s+m+1+shift+(i*5+3)%8);
 const trueCount=coverCount(rows,s,m),lo=injectionCount(rows,m,s+m),hi=injectionCount(rows,m,0);
 const enumerated=enumerateInjections(rows,s,m),tot=rows.reduce((v,d)=>v*BigInt(d),1n);
 const lowFactor=rows.reduce((v,d)=>v*BigInt(d-s-m),1n);
 if(enumerated.sum!==trueCount||enumerated.low!==lo||enumerated.high!==hi||lo>trueCount||trueCount>hi||lo*tot<hi*lowFactor)throw Error('first hit reconstruction');
 if((trueCount>0n)!==(m<=r))throw Error('feasibility');
 if(lo<trueCount&&trueCount<hi)strict++;cases++;identities+=7;labelled+=enumerated.injections;
}
const result={parameter_cases:cases,all_injection_histories:labelled,exact_integer_comparisons:identities,strict_both_bounds:strict};
console.log(JSON.stringify(result,null,2));
