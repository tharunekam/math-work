// Exact generic-extension experiment; BigInt arithmetic, no external dependencies.
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b;
const conj=([a,b])=>[a,-b];
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const extend=(X,p)=>X.flatMap(x=>[p,mul(conj(p),conj(p)),[norm(p),0n]].map(y=>mul(x,y)));
function census(X){
 const A=X.map(x=>mul([1n,2n],x)),B=A.map(([a,b])=>[-a,b]);
 const S=new Set(), cells=new Set(), equal=new Set();let g=0n,min=X.length;
 if(new Set(A.map(String)).size!==X.length||new Set([...A,...B].map(String)).size!==2*X.length)throw Error("distinct");
 for(let i=0;i<X.length;i++){
  const pin=new Set();
  for(let j=0;j<X.length;j++){
   const a=norm(X[i]),b=norm(X[j]),z=mul(X[i],X[j]);
   const c=[a<b?a:b,a<b?b:a,...z].join(",");
   cells.add(c);if(a===b)equal.add(c);
   const d=norm([A[i][0]-B[j][0],A[i][1]-B[j][1]]);
   if(d%4n)throw Error("parity");
   S.add(d);pin.add(d);g=gcd(g,d/4n);
  }min=Math.min(min,pin.size);
 }
 return {n:X.length,K:S.size,C:cells.size,E:equal.size,minPin:min,gcd:String(g)};
}
const isPrime=n=>{for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return n>1n};
function main(){
 let X=[[1n,0n]],p0=census(X),q=5n,rows=[];
 for(const p of [[3n,2n],[1n,4n],[5n,4n],[15n,28n],[101n,4n],[103n,8n]]){
  const P=norm(p);if(!isPrime(P))continue;
  X=extend(X,p);q*=P;
  const x=census(X),Cexpected=8*p0.C-2*p0.E,Kgeneric=Cexpected-p0.C+p0.K;
  if(x.C!==Cexpected||x.E!==4*p0.E||x.K>Kgeneric)throw Error("recurrence");
  const R2=X.reduce((m,z)=>norm(z)>m?norm(z):m,0n)*5n;
  if(R2>=q*q)throw Error("subperiod");
  rows.push({prime:String(P),...x,Cexpected,Kgeneric,extraLoss:Kgeneric-x.K,subperiod:true});
  p0=x;
 }
 return rows;
}

console.log(JSON.stringify(main(),null,2));
