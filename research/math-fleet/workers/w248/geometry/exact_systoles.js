function exactSharpSystoles(upper=60){
 const I=[1n,0n,0n,1n],T=[1n,1n,0n,1n],t=[1n,-1n,0n,1n],S=[0n,-1n,1n,0n],s=[0n,1n,-1n,0n];
 const W=[T,T,T,S,t,t,t,s];
 const mul=([a,b,c,d],[A,B,C,D])=>[a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D];
 const neg=x=>x.map(a=>-a),inv=([a,b,c,d])=>[d,-b,-c,a],tr=x=>x[0]+x[3],str=x=>x.join(",");
 const project=x=>x.find(v=>v!==0n)>0n?x:neg(x);
 const C=Array.from({length:8},(_,i)=>[...W.slice(i),...W.slice(0,i)].reduce(mul,I));
 if(new Set(C.map(x=>str(project(x)))).size!==8||C.some(x=>tr(x)!==11n))throw Error("distinct shifts");
 const invPairs=C.map(x=>C.findIndex(y=>str(project(y))===str(project(inv(x)))));if(invPairs.some(v=>v<0))throw Error("inverse missing");
 const rows=[];let X=C.map(x=>I);for(let j=1;j<=upper;j++){
  X=X.map((x,i)=>mul(x,C[i]));const n=tr(X[0]),r=8*j;const mod=x=>x.map(y=>(y%n+n)%n),modP=x=>{const a=mod(x),b=mod(neg(x));return [str(a),str(b)].sort()[0];};
  for(const y of X){if(tr(y)!==n||str(mod(mul(y,y)))!==str(mod(neg(I))))throw Error("Cayley-Hamilton");
  if(tr(mul(y,y))!==n*n-2n)throw Error("trace");}
  if(j<2)continue;if(n<=2n*BigInt(r))throw Error("parabolic threshold");
  const P=new Set(X.map(modP));const G=new Set(X.flatMap(y=>[str(mod(y)),str(mod(neg(y)))]));
  if(P.size!==4||G.size!==8)throw Error("unexpected half-word overlap");
  rows.push({j,n:n.toString(),systole:2*r,first_exceptional_radius:r,projective_deficit:4,signed_deficit:8});
 }
 return {C:C.map(x=>x.map(String)),inverse_rotation:invPairs,rows};}


console.log(JSON.stringify(exactSharpSystoles(60),null,2));
