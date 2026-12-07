function check(){
 const min=(a,b)=>a<b?a:b,pos=x=>x>0n?x:0n;
 let state=20261207;const next=n=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return (state>>>8)%n;};
 let graphs=0,bothExcess=0,strictBilinear=0,hinges=0;
 for(let rep=0;rep<4096;rep++){
  const n=2+next(6),m=2+next(6),N=n+m,T=BigInt(1+next(15)),p=Array.from({length:N},()=>BigInt(1+next(8)));
  const sum=xs=>xs.reduce((v,x)=>v+x,0n),A=sum(p.slice(0,n)),B=sum(p.slice(n)),a=A-T,b=B-T;
  if(a<=0n||b<=0n)continue;
  const arc=Array.from({length:N},()=>Array(N).fill(false));for(let i=0;i<n;i++)for(let j=n;j<N;j++){if(next(2))arc[i][j]=true;else arc[j][i]=true;}
  const U=p.map((_,i)=>sum(p.map((v,j)=>arc[i][j]?v:0n))),e=U.map(u=>pos(u-T)),r=U.map(u=>pos(T-u));
  const cap=i=>i<n?b:a,TA=sum(p.slice(0,n).map((v,i)=>v*e[i])),TB=sum(p.slice(n).map((v,j)=>v*e[n+j]));
  const W=[0n,0n],W0=[0n,0n];for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(arc[i][j]){
   const z=p[i]*p[j]*e[j],s=j<n?0:1;W[s]+=z;if(r[i]===0n)W0[s]+=z;
  }
  const actual=a*W0[0]+b*W0[1],expect=[0n,0n];for(let i=0;i<N;i++)expect[i<n?0:1]+=p[i]*e[i]*(cap(i)-e[i]);
  if(expect.some((v,i)=>v!==W[i]))throw Error("W moment disagrees with arcs");
  if(a*b*(actual-TA*TB)<W[0]*W[1])throw Error("bilinear inequality");
  if(W[0]*W[1]>0n)strictBilinear++;
  for(let den=2;den<=7;den++)for(let k=1;k<den;k++){const K=BigInt(k),D=BigInt(den),H=[0n,0n];
   for(let i=0;i<N;i++)H[i<n?0:1]+=p[i]*min((D-K)*e[i],K*(cap(i)-e[i]));
   if(K*(D-K)*(actual-TA*TB)<H[0]*H[1])throw Error("hinge inequality");hinges++;
  }
  graphs++;if(TA>0n&&TB>0n)bothExcess++;
 }return {graphs,bothExcess,strictBilinear,hinges};
}
console.log(JSON.stringify(check()));
