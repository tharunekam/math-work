const n=2n,m=6n*n*n,W=4n*n**3n-2n;
const step=3n*(W+1n)+1n,base=8n,T=[step*base**(2n*m+3n),step*base**(2n*m+4n)];
const A=[0n];
for(let g=0;g<2;g++)for(let j=0n;j<m;j++){
  const u=step*base**(BigInt(g)*m+j);
  A.push(u,T[g]+j-u);
}
A.sort((a,b)=>a<b?-1:a>b?1:0);
const present=new Set(),sums=new Set();
for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++){
  present.add(A[i]+A[j]);
  for(let k=j;k<A.length;k++){
    const label=A[i]+A[j]+A[k];
    if(sums.has(label))throw Error("duplicate unordered triple");
    sums.add(label);
  }
}
for(const t of T)for(let j=0n;j<m;j++)if(!present.has(t+j))throw Error("missing translated label");
if(!(W+1n<4n*n**3n&&A[Number(n-1n)]>2n*n**3n))throw Error("rank price");
console.log(JSON.stringify({sites:A.length,tripleLabels:sums.size,pairLabels:present.size,
  patternSize:Number(m),windowWidth:Number(W),occurrences:T.map(String),rank:Number(n),
  rankValue:String(A[Number(n-1n)]),twiceCube:String(2n*n**3n)}));
