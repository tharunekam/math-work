// Enumerate the reduced generalized Pell seeds through the first positive unit.
// See ChangingN4.md for the continued-fraction argument and exact arithmetic bounds.
export function normResidues(D,k,mods,period) {
 let h=BigInt(Math.floor(Math.sqrt(Number(D))));while((h+1n)**2n<=D)h++;while(h*h>D)h--;
 if(h<=k*k||4n*h>=2n**50n||!Number.isSafeInteger(period)||period<=0)throw Error('Domain of period reduction');
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 const M=mods.reduce((x,v)=>x/gcd(x,BigInt(v))*BigInt(v),1n);
 const small=M<2n**24n,m=Number(M),s=Number(h);
 let G=[1n,0n,0n,1n],F=[1,0,0,1],A=s,B=1,C=1,E=0;
 function flush(){
  if(small){const [w,x,y,z]=F,a=A%m,b=B%m,c=C%m,e=E%m;F=[(w*a+x*c)%m,(w*b+x*e)%m,(y*a+z*c)%m,(y*b+z*e)%m]}
  else{const [w,x,y,z]=G,a=BigInt(A),b=BigInt(B),c=BigInt(C),e=BigInt(E);G=[(w*a+x*c)%M,(w*b+x*e)%M,(y*a+z*c)%M,(y*b+z*e)%M]}
  A=1;B=0;C=0;E=1;
 }
 function pair(){flush();return small?[BigInt(F[0]),BigInt(F[2])]:[G[0],G[2]]}
 const gs=new Map(),rs=[[k,0n]];for(let g=1n;g<k;g++)if(k%g===0n)gs.set(Number((k/g)**2n),g);
 let p=s,q=Number(D-h*h),prev=1;
 for(let l=1;l<=period;l++){
  if(l%2===0){if(q===1){if(l!==period)throw Error('Earlier norm-one period');const [P,Q]=pair();return {P,Q,rs,modulus:M}}
   if(gs.has(q)){const g=gs.get(q),[u,v]=pair();rs.push([u*g%M,v*g%M])}}
  const a=Math.floor((s+p)/q);if(A*(a+1)>2**49)flush();
  const w=A*a+B,z=C*a+E;B=A;A=w;E=C;C=z;
  const np=a*q-p,nq=prev+a*(p-np);prev=q;p=np;q=nq;
 }throw Error('Missing norm-one period');
}
