// Exhaust the admissible shift set inside every index box through the stated K.
export function largestGaps(limit=128) {
  const f=[0n,1n];
  while(f.length<=limit) f.push(f.at(-2)+f.at(-1));
  const shifts=new Set(), report=[];
  const insert=(s,t)=>{if((f[s]&1n)||(f[t]&1n)) shifts.add(f[s]+f[t]*f[t]);};
  for(let k=2;k<=limit;k++){
    for(let i=2;i<=k;i++){insert(i,k);insert(k,i);}
    if(k<5) continue;
    const ordered=[...shifts].sort((a,b)=>a<b?-1:a>b?1:0);
    let left=0n,right=0n,multiplicity=0,widest=0n;
    for(let i=1;i<ordered.length;i++){
      const d=ordered[i]-ordered[i-1];
      if(d>widest){widest=d;left=ordered[i-1];right=ordered[i];multiplicity=1;}
      else if(d===widest)multiplicity++;
    }
    const A=f[k]+f[k-1]**2n, B=f[k]**2n+1n;
    if(left!==A||right!==B||multiplicity!==1)throw Error("failed at k="+k);
    if(k<=10||[25,49,73,100,128].includes(k))report.push({k,shifts:shifts.size,A:A.toString(),B:B.toString(),missing:(B-A-1n).toString()});
  }
  return report;
}
if (import.meta.url === 'file://'+process.argv[1]) console.log(JSON.stringify(largestGaps()));
