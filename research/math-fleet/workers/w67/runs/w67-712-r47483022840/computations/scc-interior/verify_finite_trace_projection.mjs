export function replay(){
 const dims=[[2,2],[2,3],[3,2],[3,3],[3,4]];let checks=0,refined=0,rankone=0;
 for(const [n,b] of dims)for(let bits=0;bits<2**(n*b);bits++)for(let test=0;test<3;test++){
 const all=k=>Array.from({length:k},(_,i)=>i),I=all(n),J=all(b),sum=xs=>xs.reduce((a,x)=>a+x,0n),p=I.map(i=>BigInt(1+(test*i+test)%4)),q=J.map(i=>BigInt(1+(test*i+2*test)%5)),A=sum(p),B=sum(q);
 const X=I.map(i=>J.map(j=>(bits>>(b*i+j))&1)),U=I.map(i=>sum(J.map(j=>X[i][j]?q[j]:0n))),E=sum(I.map(i=>p[i]*U[i])),V=A*sum(I.map(i=>p[i]*U[i]**2n))-E**2n;
 const dist=I.map(i=>I.map(j=>sum(J.map(l=>X[i][l]===X[j][l]?0n:q[l])))),rows=I.map(i=>sum(I.map(j=>p[j]*dist[i][j]))),S=sum(I.map(i=>p[i]*rows[i]));
 const H=sum(I.flatMap(i=>I.map(j=>p[i]*p[j]*dist[i][j]**2n))),Hc=sum(I.flatMap(i=>I.map(j=>p[i]*p[j]*(A*A*dist[i][j]-A*(rows[i]+rows[j])+S)**2n))),k=BigInt(Math.min(n-1,b)),T=S*B,d=2n*k*V>T?2n*k*V-T:0n;
 const rowVariance=sum(I.map(i=>p[i]*(A*rows[i]-S)**2n));
 if(A**4n*H!==A*A*S*S+2n*A*rowVariance+Hc)throw Error("endpoint decomposition");
 if(k===1n){if(Hc!==A*A*S*S)throw Error("rank one");rankone++;}
 else {if(Hc*B*B*k*(k-1n)<A*A*((k-1n)*T*T+d*d))throw Error("spectral lower bound");if(d>0n)refined++;}
 checks++;}
 return {checks,refined,rankone};}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));