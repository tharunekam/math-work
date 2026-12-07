function checkCentralCosets(n) {
 const m=n/2;if(n<6||m%1)throw Error("expected even level at least 6");
 const mod=v=>(v%n+n)%n,enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 function edges(k){const d=k%n;let x=(k-d)/n;const c=x%n;x=(x-c)/n;const b=x%n,a=(x-b)/n;return [enc(a,(b+a)%n,c,(d+c)%n),enc(a,(b-a+n)%n,c,(d-c+n)%n),enc(b,(n-a)%n,d,(n-c)%n),enc((n-b)%n,a,(n-d)%n,c)];}
 const id=enc(1,0,0,1),seen=new Map([[id,0]]),queue=[id];
 for(let i=0;i<queue.length;i++){const k=queue[i],h=seen.get(k);for(const nb of edges(k))if(!seen.has(nb)){seen.set(nb,h+1);queue.push(nb);}}
 const rows=[],known=new Set;let prescribedT=0,prescribedFour=0;
 for(let z=1;z<n;z++)if(z*z%n===1){
  const mats=[[z,m,0,z],[z,0,m,z],[mod(z*(1+m)),m,m,mod(z*(1+m))]].map(r=>enc(...r));
  const central=enc(z,0,0,z),describe=k=>{const h=seen.get(k),near=edges(k).map(v=>seen.get(v));if(near.some(w=>Math.abs(w-h)!==1))throw Error("no parity");return [h,...near];};
  const profiles=mats.map(describe),cent=describe(central),tot=profiles.filter(([h,t,T])=>Math.max(t,T)<h).length,
   four=profiles.filter(([h,...near])=>Math.max(...near)<h).length;
  for(const k of [central,...mats]){if(known.has(k))throw Error("overlapping scalar orbits");known.add(k);}
  if(z!==1&&z!==n-1){if(tot!==3||four<2||Math.max(...cent.slice(1))>=cent[0])throw Error("scalar orbit theorem");}
  if(profiles[0][1]>=profiles[0][0]||profiles[0][2]>=profiles[0][0])throw Error("antipode not T maximum");
  prescribedT+=tot+Number(Math.max(...cent.slice(1,3))<cent[0]);prescribedFour+=four+Number(Math.max(...cent.slice(1))<cent[0]);
  rows.push({z,center:cent,lines:profiles});
 }
 if(prescribedT<4*rows.length-6||prescribedFour<3*rows.length-5)throw Error("aggregate count");
 return {n,order:seen.size,scalarRoots:rows.length,prescribedT,prescribedFour,rows};
}
console.log(JSON.stringify(Array.from({length:38},(_,i)=>checkCentralCosets(6+2*i))));
