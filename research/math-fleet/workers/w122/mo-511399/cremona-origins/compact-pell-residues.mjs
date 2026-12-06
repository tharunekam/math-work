function intSqrt(n) {
 let h=BigInt(Math.floor(Math.sqrt(Number(n))));
 while((h+1n)**2n<=n)h++;while(h*h>n)h--;
 return h;
}
// Track complete quotients in the reduced cycle using q_next=q_prev+a*(p-p_next).
// A single BigInt step sets the initial state. All later integers are below 2^53 here.
function line(D,m,z,cap,visit) {
 const s=intSqrt(D),floor=(a,b)=>a/b-(a%b&&((a<0n)!==(b<0n))?1n:0n);
 const a0=floor(s-z,m);let firstP=m*a0+z;
 const h=Number(s);let p=Number(firstP),q=Number((D-firstP*firstP)/m),prev=Number(m),sg=-1;
 if(!(D>m*m&&4n*s<2n**50n&&firstP>0n&&firstP<=s))throw Error('Outside fast continued fraction domain');
 let anchor=null;
 for(let length=1;length<=cap;length++){
   if(visit&&length===1)visit(Number(a0));
   if(q===sg)return {length,found:true};
   if(q>0&&p<=h&&p+q>h&&p+h>=q) {
     if(!anchor)anchor=[p,q,sg];
     else if(p===anchor[0]&&q===anchor[1]&&sg===anchor[2])return {length,found:false};
   }
   const a=Math.floor((h+p)/q),np=q*a-p,nq=prev+a*(p-np);
   if(visit)visit(a);
   prev=q;p=np;q=nq;sg=-sg;
 }
 throw Error('Unfinished continued fraction');
}
function compactTrace(D,m,z,M,cap) {
 const status=line(D,m,z,cap,null);
 if(!status.found)return {...status};
 const limit=2**48;
 let a=1,b=0,c=0,d=1,U=1n,V=0n,W=0n,T=1n;
 function flush(){
   const A=BigInt(a),B=BigInt(b),C=BigInt(c),E=BigInt(d);
   [U,V,W,T]=[(U*A+V*C)%M,(U*B+V*E)%M,(W*A+T*C)%M,(W*B+T*E)%M];
   a=1;b=0;c=0;d=1;
 }
 function append(t){
   if(Math.max(a,b,c,d)>limit/(Math.abs(t)+1))flush();
   [a,b,c,d]=[a*t+b,a,c*t+d,c];
 }
 const repeat=line(D,m,z,status.length,append);
 if(!repeat.found)throw Error('Inconsistent witness');
 flush();
 const H=(m*U+z*W)%M;
 if((H*H-D*W*W-m)%M!==0n)throw Error('Modular norm');
 return {...status,u:H,v:W};
}

// Compute the two primitive congruence lines independently from their continued fractions.
export function compactOrbits(D,k,moduli,cap) {
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const M=moduli.reduce((x,y)=>x/gcd(x,BigInt(y))*BigInt(y),1n);
  const unit=compactTrace(D,1n,0n,M,cap),m=k*k,rs=[[k,0n]],traces=[];
  if(!unit.found)throw Error('Norm-one period');
  for(let z=0n;z<m;z++){
    if((z*z-D)%m!==0n)continue;
    const v=compactTrace(D,m,z,M,cap);
    traces.push({root:String(z),length:v.length,found:v.found});
    if(v.found)rs.push([v.u,v.v]);
  }
  return {P:unit.u,Q:unit.v,rs,modulus:M,period:unit.length,traces};
}
