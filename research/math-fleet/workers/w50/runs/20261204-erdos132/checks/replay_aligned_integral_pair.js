const replay = function replay(){
 let cases=0,edges=0,comparisons=0; const cmp=(a,b)=>a<b?-1:a>b?1:0; const sq=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n;
 for(let k=0;k<512;k++){
  const n=2+k%9; const P=Array.from({length:n},(_,i)=>[BigInt(i*i+3*k-41),BigInt(((i+1)*(k+17))%101-50)]);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
   let dx=P[b][0]-P[a][0],dy=P[b][1]-P[a][1],s=dx*dx+dy*dy;
   let Z=P.map(([x,y])=>[dx*(x-P[a][0])+dy*(y-P[a][1]),dx*(y-P[a][1])-dy*(x-P[a][0])]);
   if(s<=0n||Z[a][0]!==0n||Z[a][1]!==0n||Z[b][0]!==s||Z[b][1]!==0n)throw Error("anchor");
   let ds=[],es=[];
   for(let i=0;i<n;i++)for(let j=i;j<n;j++){let d=sq(P[i],P[j]),e=sq(Z[i],Z[j]);if(e!==s*d||((d===0n)!==(e===0n)))throw Error("distance");ds.push(d);es.push(e);edges++}
   for(let i=0;i<ds.length;i++)for(let j=0;j<ds.length;j++){if(cmp(ds[i],ds[j])!==cmp(es[i],es[j]))throw Error("profile");comparisons++}
   cases++;
  }
 }
 return {cases,edges,comparisons,failures:0,scope:"Exact BigInt replay of integer instances; not kernel verification."};
};
console.log(JSON.stringify(replay(),null,2));
