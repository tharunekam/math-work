function separated(){
const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true},gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const P=[5,17,29];const L=P.reduce((a,p)=>a*BigInt(p),1n);let triple;
for(let p=100001;p<200000&&!triple;p+=4)if(prime(p))for(let t=12;t<=360;t+=12)if(gcd(BigInt(2*t),L)===1n&&prime(p+t)&&prime(p+2*t)){const bound=6n*L+4n*BigInt(t)*P.reduce((a,q)=>a+L/BigInt(q),0n);if(BigInt(p)>bound){triple=[p,p+t,p+2*t];break}}
if(!triple)throw Error("none");const ps=[...P,...triple],t=triple[1]-triple[0],bound=6n*L+4n*BigInt(t)*P.reduce((a,q)=>a+L/BigInt(q),0n),Q=ps.reduce((a,p)=>a*BigInt(p),1n),w=ps.map(p=>Q/BigInt(p)),U=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
const map=new Map();let pairs=0;
for(let k=0;k<4**6;k++){const d=Array.from({length:6},(_,i)=>U[(k>>(2*i))&3]);const x=d.reduce((a,v,i)=>a+v[0]*w[i],0n),y=d.reduce((a,v,i)=>a+v[1]*w[i],0n),D=(x*x+y*y).toString(),G=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)G.push(Number(d[i][0]*d[j][0]+d[i][1]*d[j][1]));const sig=G.join(","),old=map.get(D);if(old!==undefined&&old!==sig)throw Error("Gram mismatch");map.set(D,sig);pairs++}
return {previous:P,triple,step:t,denominator:L.toString(),bound:bound.toString(),gcd:gcd(BigInt(2*t),L).toString(),mixedEdges:pairs,actualPalette:map.size}}
console.log(JSON.stringify(separated(),null,2));
