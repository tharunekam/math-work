function reflectionQuarticAudit(){
 const L=12n,L4=L**4n,C=9n*14n**4n;
 const result={path_controls:0,even_controls:0,odd_controls:0,long_controls:0,quartic_expansions:0,finite_raw_bounds:0,strict_bounds:0,integral_graph_path_controls:0,discard_checks:0};
 function assert(p){if(!p)throw Error("exact raw path assertion")}
 function path(xs,h,S0,S1,actual=false){
  let n=BigInt(xs.length),T=0n,V=0n,M=0n,W=0n,E=0n,B=0n,d=h*h;
  const a=xs.map(x=>x<0n?-x:x);for(const x of a)T+=x;
  for(let i=0;i<a.length;i++){let z=n*a[i]-T;V+=z*z;M+=z**3n;W+=z**4n;E+=(d*L*L-a[i]*a[i])**2n;B+=xs[i]<0n?-1n:xs[i]>0n?1n:0n;}
  let H=h*L;
  let sq=n*(T*T-n*n*H*H)+3n*V;
  assert(n**5n*E===sq*sq+4n*H*H*V*n**3n+W*n-9n*V*V+4n*T*M*n);
  result.quartic_expansions++;
  if(n%2n===0n){assert(M===0n);result.even_controls++;}else result.odd_controls++;
  if(n>=15n)result.long_controls++;
  // c=1/2, exact denominator 2*d*L^4, C common even error.
  let rhs=(2n*(4n*n-4n*S0-6n*S1)+(B<0n?-B:B))*d*L4-2n*C*n*L4;
  assert(2n*E>=rhs);
  result.finite_raw_bounds++;if(2n*E>rhs)result.strict_bounds++;
  if(actual)result.integral_graph_path_controls++;else result.path_controls++;
 }
 for(let h of [1000n,10000n,1000000n])for(let k=1;k<=60;k++)for(let a=-24;a<=24;a++)for(let start=0;start<=1;start++)for(let sign of [-1n,1n]){
   let x=sign*(h*L+BigInt(a)),col=start,v=[x],s=[BigInt(k),BigInt(k)];for(let i=1;i<k;i++){x=-BigInt(col)*L-x;v.push(x);s[col]-=2n;col=1-col;}
   path(v,h,s[0],s[1]);
 }
 // Exact integral spectra of K_(1,r^2) and K3 after removing roots |mu|<=1:
 // a two-root color-0 path and the isolated +2 root, respectively.
 for(let r=2n;r<=30n;r++)for(let h of [1000n,10000n,1000000n]){
   path([r*L,-r*L],h,0n,2n,true);path([2n*L],h,1n,1n,true);
 }
 for(let d=17n;d<=10016n;d++){assert((d-1n)**2n>=15n*d);result.discard_checks++}
 return result;
}
console.log(JSON.stringify(reflectionQuarticAudit(), null, 2));
