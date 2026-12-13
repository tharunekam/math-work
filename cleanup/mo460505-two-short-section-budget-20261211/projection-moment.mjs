// Exact necessary integer profiles from PROJECTION-MOMENT.md. No dependencies.
const rows=[];
const C=x=>x*(x-1)/2;
for(let s1=0;s1<=37;s1++)for(let s2=0;s1+2*s2<=37;s2++){
  const a=37-s1-2*s2;if(a%3)continue;const s3=a/3;
  for(let t1=0;t1<=49;t1++)for(let t2=0;t1+2*t2<=49;t2++){
    const b=49-t1-2*t2;if(b%3)continue;const t3=b/3;
    const n=s1+s2+s3+t1+t2+t3,U=34-n;
    if(U<2||U>5)continue;
    if(U>4)throw Error("label capacities");
    for(let e=0;e<=1;e++){
      const n1=s1+t1,n2=s2+t2,n3=s3+t3;
      const v=Array(81+e).fill(6).concat(Array(6-2*e).fill(3),Array(e).fill(0),
        Array(n1).fill(6),Array(n2).fill(3),Array(n3).fill(0),[6,6],Array(U-2).fill(9));
      const sum=v.reduce((a,b)=>a+b,0),pairs=v.reduce((a,b)=>a+C(b),0);
      if(v.length!==121||sum!==546||pairs!==1239+9*e+27*U+9*n1)throw Error("identity");
      const hist=[0,3,6,9].map(x=>v.filter(y=>y===x).length);
      if(hist.join(",")!==[n3+e,n2+6-2*e,n1+83+e,U-2].join(","))throw Error("histogram");
      const M=(pairs-861)/3;
      if(M!==126+3*e+9*U+3*n1||M<144||M>171||n-21<9||s1+s2+s3-6<7||n3-21<1)
        throw Error("bounds");
      rows.push({U,e,n1,n2,n3,ns:s1+s2+s3,nt:t1+t2+t3,J:n-21,Js:s1+s2+s3-6,Fempty:n3-21,M});
    }
  }
}
const range=(a,k)=>[Math.min(...a.map(r=>r[k])),Math.max(...a.map(r=>r[k]))];
const summary={rows:rows.length,U:[...new Set(rows.map(r=>r.U))].sort(),
  bounds:Object.fromEntries(["n1","n2","n3","ns","nt","J","Js","Fempty","M"].map(k=>[k,range(rows,k)])),
  byU:[2,3,4].map(U=>{const a=rows.filter(r=>r.U===U);return {U,rows:a.length,M:range(a,"M"),n3:range(a,"n3")}})};
if(rows.length!==90)throw Error("profile count");
console.log(JSON.stringify(summary,null,2));
