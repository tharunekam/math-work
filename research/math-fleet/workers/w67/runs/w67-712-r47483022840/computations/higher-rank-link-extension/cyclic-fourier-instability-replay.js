function replay(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const fac=n=>{let z=1n;for(let i=1;i<=n;i++)z*=BigInt(i);return z};
 const patterns=m=>{let out=[],r=m+1;function rec(a,s){if(a.length===m){if(s===r)out.push([a,fac(r)/a.reduce((p,x)=>p*fac(x),1n)]);return}for(let x=0;x<=r-s;x++)if(s+x>=a.length+2)rec([...a,x],s+x)}rec([],0);return out};
 const stats=(m,v)=>{let q=v.length,C=d=>v.reduce((z,x,i)=>z+BigInt(x)*BigInt(v[(i+d)%q]),0n),W=v.reduce((s,x,i)=>{let a=0n;for(let j=0;j<m;j++)a+=BigInt(v[(i+j)%q]);return s+a*a},0n),D=BigInt((m-1)*(m-3))*C(0)-2n*C(m);for(let d=1;d<=m-2;d++)D+=2n*C(d);return {W,D}};
 // Polynomial identities, using exact integer coefficients.
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)),mul=(a,b)=>a.reduce((s,x,i)=>add(s,[...Array(i).fill(0n),...b.map(y=>x*y)]),[]),scale=(a,k)=>a.map(x=>x*k);
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);let T=[[1n],[0n,1n]];for(let i=2;i<=4;i++)T.push(add(mul([0n,2n],T[i-1]),scale(T[i-2],-1n)));
 let D=add([3n],scale(add(add(T[1],T[2]),scale(T[4],-1n)),2n)),W=add(add([4n],scale(T[1],6n)),add(scale(T[2],4n),scale(T[3],2n))),S=add(D,scale(W,-16n));assert(eq(S,[-1n,2n,-108n,-128n,-16n]),"rank-five Fourier polynomial");
 let shifted=[],pow=[1n];for(let c of S){shifted=add(shifted,scale(pow,c));pow=mul(pow,[-1n,1n])}assert(eq(shifted,[1n,-102n,180n,-64n,-16n]),"shifted polynomial");
 // Exact rational inequalities in the analytic threshold proof.
 const n=157n,d=1050n;assert(90n*(12n*n*n*d*d-n**4n)>24n*d**4n,"cos(pi/21) rational lower bound");assert(529n-102n*5n>0n,"q23 strict lower bound");
 let examples=[],windows=0;
 for(const [m,q,s,v] of [
 [4,23,566,[104,-99,96,-92,85,-78,68,-58,46,-33,20,-7,-7,20,-33,46,-58,68,-78,85,-92,96,-99]],
 [4,25,306,[100,-99,97,-93,88,-81,73,-64,54,-43,31,-19,6,6,-19,31,-43,54,-64,73,-81,88,-93,97,-99]],
 [5,17,121,[98,-85,45,9,-60,93,-98,74,-27,-27,74,-98,93,-60,9,45,-85]],
 [5,18,121,[100,-77,17,50,-94,94,-50,-17,77,-100,77,-17,-50,94,-94,50,17,-77]],
 [5,22,121,[100,-84,42,14,-65,96,-96,65,-14,-42,84,-100,84,-42,-14,65,-96,96,-65,14,42,-84]]
 ]){
   assert(v.length===q&&v.reduce((a,b)=>a+b,0)===0,"zero total");let N=v.map(x=>BigInt(s+x)),r=m+1;assert(N.every(x=>x>0n),"positive masses");
   let {D,W}=stats(m,v);assert(D>BigInt(m)**BigInt(m-2)*W,"strict negative Hessian direction");
   let P=0n,A=0n,pats=patterns(m);
   for(let j=0;j<q;j++){for(let [a,c] of pats){P+=a.reduce((p,x,i)=>p*N[(j+i)%q]**BigInt(x),c);windows++}let tail=-N[(j+m)%q];for(let d=1;d<=m-2;d++)tail+=N[(j+d)%q];A+=N[j]**BigInt(m)*tail}
   const F=P-BigInt(r)*A,den=BigInt(q*s)**BigInt(r),balanced=BigInt(q)*(BigInt(m)**BigInt(m)-BigInt(r*(m-3)))*BigInt(s)**BigInt(r);assert(F<balanced&&F>0n,"exact construction improves");
   const gain=balanced-F;
   if(m===4&&q===23)assert(gain*2059629760000000000n>1198034655n*den,"strict improvement over prior q23 result");
   const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(den-F,den);
   examples.push({m,q,scale:s,v,D:String(D),W:String(W),missing_numerator:String(F),denominator:String(den),gain_numerator:String(gain),lower:String((den-F)/g)+"/"+String(den/g)});
 }
 return {allPassed:true,exactPolynomialIdentities:2,exactThresholdInequalities:2,explicitMassProfiles:examples.length,weightedWindowEvaluations:windows,examples};
}
console.log(JSON.stringify(replay(),null,2));
