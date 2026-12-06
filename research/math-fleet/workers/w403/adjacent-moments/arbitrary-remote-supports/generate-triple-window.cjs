"use strict";

function shadow(limit, base, stopSum) {
  const modulus=1n<<BigInt(limit), mask=modulus-1n, n0=BigInt(base);
  const degree=Math.ceil(Math.sqrt(2*limit))+1;
  const elementary=Array(degree+1).fill(0n), fac=[1n]; elementary[0]=1n;
  for(let j=1;j<=degree+1;j++) fac[j]=fac[j-1]*BigInt(j);
  let count=0, sum=0, previous=0, q=1n, occupied=0n;
  for(;;){
    const diff=(n0-q)&mask;
    if (!diff) break;
    const e=(diff&-diff).toString(2).length-1;
    if (e<=previous) throw Error("nonincreasing shadow");
    const shift=BigInt(e), partmask=mask>>shift;
    let q2=0n;
    for (let j=0;j<=Math.min(count,degree);j++)
      q2+=fac[j+1]*(elementary[j]&partmask);
    q=(q+((q2&partmask)<<shift))&mask;
    for(let j=Math.min(count+1,degree);j>=1;j--)
      elementary[j]=(elementary[j]+((elementary[j-1]&partmask)<<shift))&mask;
    count++;sum+=e;previous=e;occupied|=1n<<shift;
    if(sum>=stopSum)break;
  }
  return {limit,base:String(base),count,exponentSum:sum,last:previous,bits:occupied.toString(16)};
}

function tripleWindowRows(maximum, first, last) {
  const rows=[];
  for(let a=first;a<=last;a++){
    const M=1n<<BigInt(a);
    for(const type of ["leading-adjacent","terminal-adjacent"]){
      const r=type==="leading-adjacent"?1:2;
      const low=r===1?1n+9n*M+24n*M*M:1n+3n*M;
      const coefficients=r===1?[low,3n+36n*M+120n*M*M]:[low,9n+36n*M,24n+120n*M];
      const cost=(coefficients.reduce((x,y)=>x+y,0n)-1n).toString(2).length;
      const target=r*maximum+cost+1;
      let precision=Math.ceil(2.1*Math.sqrt(target)),row;
      for(;;){
        row=shadow(precision,low,target);
        if(row.exponentSum>=target)break;
        precision=Math.ceil(precision*1.1);
      }
      rows.push({a,type,cost,...row,through:Math.floor((row.exponentSum-cost-1)/r)});
    }
  }
  return rows;
}

const data = {maxExponent:100000000,smallMaximum:100000,lowerExponentRange:[1,13],
  rows:tripleWindowRows(100000000,1,13)};
process.stdout.write(JSON.stringify(data, null, 2) + "\n");
