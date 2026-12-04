
function squareRoot(n){if(n<0n)return null;if(n<2n)return n;let r=BigInt(Math.floor(Math.sqrt(Number(n))));while(r*r>n)r--;while((r+1n)*(r+1n)<=n)r++;return r*r===n?r:null;}
function allSlopes(x){
 const P=x.reduce((a,b)=>a*b,1),rt=Math.round(Math.sqrt(P));if(rt*rt!==P)throw Error("product must be square");
 const choices=[[0,1,2,3],[0,2,1,3],[0,3,1,2]].map(ix=>{
  const [w,z,u,v]=ix.map(i=>x[i]),A=w*z,B=u*v,S=B*(w+z)+A*(u+v),T=A+B,D=B*(w+z)-A*(u+v),E=B-A;
  const H=Math.floor(((Math.abs(D)+Math.abs(E))**2-1)/(4*P));return{S,T,D,E,H};
 }).sort((a,b)=>a.H-b.H);
 const {S,T,D,E,H}=choices[0],results=new Set();
 function consider(n,d){if(d===0n||n%d!==0n)return;const a=n/d;if(a<=0n)return;
  const y=squareRoot(x.reduce((prod,t)=>prod*(BigInt(t)*a+1n),1n));if(y===null)return;
  results.add(a.toString());
 }
 for(let h=0;h<=H;h++){
  const K=BigInt(D)*BigInt(D)-4n*BigInt(P)*BigInt(h),L=2n*BigInt(D)*BigInt(E)-2n*BigInt(h)*BigInt(S),M=BigInt(E)*BigInt(E)-2n*BigInt(h)*BigInt(T)+BigInt(h)*BigInt(h);
  if(K===0n){if(L!==0n)consider(-M,L);else if(M===0n)throw Error("unexpected square polynomial");continue;}
  const ds=L*L-4n*K*M;if(ds<0n)continue;const mod=ds%64n;if(![0n,1n,4n,9n,16n,17n,25n,33n,36n,41n,49n,57n].includes(mod))continue;
  const sq=squareRoot(ds);if(sq!==null){consider(-L+sq,2n*K);consider(-L-sq,2n*K);}
 }
 return{slopes:[...results].map(BigInt).sort((a,b)=>a<b?-1:a>b?1:0),gap_bound:H,chosen:choices[0]};
}
function rowCheck(abc,x){const ys=[];for(const v of x){const y=squareRoot(abc.reduce((t,a)=>t*(a*BigInt(v)+1n),1n));if(y===null)return null;ys.push(y.toString());}return{abc:abc.map(String),x,y:ys};}
return {allSlopes,rowCheck};