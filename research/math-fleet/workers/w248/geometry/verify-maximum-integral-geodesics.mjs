function extremesByBFS(R,projective){const canonical=A=>projective&&A.find(v=>v!==0)<0?A.map(v=>-v):A,key=A=>A.join(","),I=[1,0,0,1],pts=[I],seen=new Map([[key(I),[0,1n]]]),hist=Array.from({length:R+1},()=>[0n,0]);const side=([a,b,c,d])=>(projective?[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c]]:[[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]]).map(canonical);for(let i=0;i<pts.length;i++){const p=pts[i],[h,w]=seen.get(key(p));if(w>hist[h][0])hist[h]=[w,1];else if(w===hist[h][0])hist[h][1]++;if(h===R)continue;for(const u of side(p)){const id=key(u);if(!seen.has(id)){seen.set(id,[h+1,0n]);pts.push(u);}const r=seen.get(id);if(r[0]===h+1)r[1]+=w;}}return {vertices:pts.length,ranks:hist.map(([w,n])=>[String(w),n])};}
for(const projective of [false,true]){
 const observed=extremesByBFS(18,projective),mu=projective?1n:2n,U=[0n,1n,mu];
 for(let j=3;j<=15;j++)U.push(mu*(U[j-1]+U[j-2]));
 for(let d=0;d<=18;d++){const [raw,n]=observed.ranks[d],u=U[Math.floor((d+3)/2)];
  const largest=projective?u:d<2?1n:u/2n>2n*BigInt(d-1)?u/2n:2n*BigInt(d-1);
  const count=projective?(d<3?[1,3,6][d]:d%2?2:4):(d<7?[1,4,1,2,2,6,2][d]:d%2?4:8);
  if(BigInt(raw)!==largest||n!==count)throw Error("sharp bound or maximizing population mismatch");
 }
 console.log(JSON.stringify({alphabet:projective?"projective":"signed",...observed}));
}
