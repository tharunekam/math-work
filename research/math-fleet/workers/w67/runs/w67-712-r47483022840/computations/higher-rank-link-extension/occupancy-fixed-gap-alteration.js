"use strict";
function replay(){
 const S=10n**30n,P=1000000n,ceil=(a,b)=>(a+b-1n)/b;
 function groups(r,g){
  let k=r+g,q=k-1,C=Array.from({length:k+1},()=>Array(k+1).fill(0n)),f=[1n];
  for(let i=0;i<=k;i++){C[i][0]=C[i][i]=1n;for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];if(i)f.push(f[i-1]*BigInt(i))}
  const bin=(a,b)=>b<0||a<0||b>a?0n:C[a][b],fall=f[k]/f[r];
  let T=Array.from({length:q+1},()=>Array(k+1).fill(0n));T[0][0]=1n;
  for(let s=1;s<=q;s++)for(let n=2*s;n<=k;n++)for(let i=2;i<=n-2*(s-1);i++)T[s][n]+=C[n][i]*T[s-1][n-i];
  function bounds(s,u){let N=bin(s,g)+(g>=2?BigInt(s-u)*bin(s-1,g-2):0n);if(N<1n)N=1n;
   let R=s<g?fall:u>=g?1n:BigInt(Math.floor((k-u)/(s-g+1)))**BigInt(g-u);if(R>fall)R=fall;return {N,R}}
  let rows=[];for(let s=1;s<=q;s++)for(let u=0;u<=s;u++){let W=bin(q,s)*bin(s,u)*(f[k]/f[k-u])*T[s-u][k-u];if(W)rows.push({s,u,W,...bounds(s,u)})}
  if(rows.reduce((a,b)=>a+b.W,0n)!==BigInt(q)**BigInt(k))throw Error("mass");
  return {r,g,k,q,fall,f,rows,bounds}
 }
 let parents=0,children=0,groupChecks=0;
 for(let r=3;r<=5;r++)for(let g=1;g<=3;g++){
  let {k,q,f,fall,rows,bounds}=groups(r,g),mass=new Map();
  function test(b){parents++;let s=b.filter(x=>x>0).length,u=b.filter(x=>x===1).length,key=s+","+u,W=f[k]/b.reduce((a,v)=>a*f[v],1n);
   mass.set(key,(mass.get(key)||0n)+W);let N=0n,min=fall;
   function del(i,left,prod){if(i===q){if(left===0){N++;children++;if(prod<min)min=prod}return}for(let j=0;j<=Math.min(left,b[i]);j++)del(i+1,left-j,prod*f[b[i]]/f[b[i]-j])}
   del(0,g,1n);let z=bounds(s,u);if(N<z.N||min>z.R)throw Error("occupancy bound");
  }
  function rec(left,i,b){if(i===q-1){test([...b,left]);return}for(let j=0;j<=left;j++)rec(left-j,i+1,[...b,j])}
  rec(k,0,[]);for(let row of rows){groupChecks++;if(mass.get(row.s+","+row.u)!==row.W)throw Error("group mass")}
 }
 function upPow(base,e){let acc=S;while(e>0n){if(e%2n)acc=ceil(acc*base,S);e/=2n;if(e)base=ceil(base*base,S)}return acc}
 let results=[];
 for(let r of [14,20,32,50,64,100,128])for(let g of [2,3,4]){
  let {q,k,fall,rows}=groups(r,g),den0=fall*BigInt(q)**BigInt(r);
  let a=rows.map(({W,R,N})=>[Number(W*R)/Number(den0),Number(N)]);
  function approx(j){let p=j/1e6,log=Math.log1p(-p);return p+a.reduce((sum,[w,n])=>sum+w*Math.exp(n*log),0)}
  let lo=0,hi=1e6;while(hi-lo>5){let x=Math.floor((2*lo+hi)/3),y=Math.floor((lo+2*hi)/3);if(approx(x)<approx(y))hi=y;else lo=x}
  let best=lo;for(let j=lo;j<=hi;j++)if(approx(j)<approx(best))best=j;
  let p=BigInt(best),base=S*(P-p)/P,num=den0*S*p/P;
  for(let {W,R,N} of rows)num+=W*R*upPow(base,N);
  let den=den0*S,lower=Number((den-num)*1000000000n/den);
  results.push({r,g,k,q,pNumerator:best,pDenominator:1e6,lower,upperNumerator:num.toString(),upperDenominator:den.toString(),rows:rows.length})
 }
 return {parents,children,groupChecks,scale:S.toString(),results}
}
console.log(JSON.stringify(replay(),null,2));
