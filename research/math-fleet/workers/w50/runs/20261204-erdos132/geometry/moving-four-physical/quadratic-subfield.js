'use strict';
const {numberField}=require('./number-field.js');
const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a),mod=(a,n)=>(a%n+n)%n;
function inverse(a,n){let u=0n,v=1n,i=n,j=mod(a,n);while(j){const q=i/j;[i,j]=[j,i-q*j];[u,v]=[v,u-q*v];}if(i!==1n)throw Error('nonunit inverse');return mod(u,n);}
function poly(m){
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a;};
 const plus=(a,b,s=1n)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0n)+s*(b[i]||0n),m)));
 const scale=(a,k)=>trim(a.map(v=>mod(v*k,m)));
 const mul=(a,b)=>{const c=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c.map(t=>mod(t,m)));};
 const rem=(a,b)=>{a=a.slice();const iv=inverse(b.at(-1),m);while(a.length>=b.length){let k=a.length-b.length,c=a.at(-1)*iv;
   for(let i=0;i<b.length;i++)a[i+k]=mod(a[i+k]-b[i]*c,m);trim(a);}return a;};
 const mon=a=>a.length?scale(a,inverse(a.at(-1),m)):a;
 const common=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b)];return mon(a);};
 const pow=(a,k,f)=>{let r=[1n];for(;k;k>>=1n){if(k&1n)r=rem(mul(r,a),f);a=rem(mul(a,a),f);}return r;};
 return {trim,plus,scale,mul,rem,mon,common,pow};
}
function factors(h,p){
 const R=poly(p),f=R.mon(h.map(v=>mod(v,p))),d=f.length-1,der=f.slice(1).map((q,i)=>mod(q*BigInt(i+1),p));
 if(R.common(f,R.trim(der)).length>1)return null;
 let frob=[1n],xp=R.pow([0n,1n],p,f);const A=Array.from({length:d},()=>Array(d));
 for(let j=0;j<d;j++){for(let i=0;i<d;i++)A[i][j]=mod((frob[i]||0n)-(i===j?1n:0n),p);frob=R.rem(R.mul(frob,xp),f);}
 const ids=[];let r=0;
 for(let j=0;j<d&&r<d;j++){let y=r;while(y<d&&!A[y][j])y++;if(y===d)continue;[A[y],A[r]]=[A[r],A[y]];
  const iv=inverse(A[r][j],p);A[r]=A[r].map(t=>mod(t*iv,p));for(let i=0;i<d;i++)if(i!==r&&A[i][j]){const a=A[i][j];A[i]=A[i].map((v,l)=>mod(v-a*A[r][l],p));}ids.push(j);r++;}
 const free=Array.from({length:d},(_,i)=>i).filter(i=>!ids.includes(i));let pieces=[f];
 for(const j of free){if(pieces.length===free.length)break;const v=Array(d).fill(0n);v[j]=1n;for(let i=0;i<r;i++)v[ids[i]]=mod(-A[i][j],p);
  const next=[];for(const g of pieces){if(g.length===2){next.push(g);continue;}for(let a=0n;a<p;a++){const k=R.common(g,R.plus(v,[-a]));if(k.length>1)next.push(k);}}
  pieces=next;
 }if(pieces.length!==free.length)throw Error('Berlekamp decomposition count');
 return {f,pieces};
}
function rational(a,n){
 if(!a)return [0n,1n];let u=n,v=a,x=0n,y=1n;while(2n*v*v>n){const q=u/v;[u,v]=[v,u-q*v];[x,y]=[y,x-q*y];}
 if(y<0n){v=-v;y=-y;}if(!y||2n*y*y>n||gcd(v,y)!==1n||mod(v-a*y,n))return null;return [v,y];
}
// Find a root of z²−e z+1 in Q[t]/h. The returned elements are always
// verified by direct substitution in characteristic zero.
function splitQuad(h,e,maxBits=350){
 h=h.map(BigInt);const d=h.length-1,K=numberField(h),E=BigInt(e),disc=E*E-4n,split=[];let inert;
 for(let j=5;j<103;j+=2){if(Array.from({length:Math.floor(Math.sqrt(j))-1},(_,i)=>i+2).some(t=>!(j%t)))continue;
  const p=BigInt(j);if(!(h[d]%p)||!(disc%p))continue;const rr=[];for(let z=0n;z<p;z++)if(!mod(z*z-E*z+1n,p))rr.push(z);
  const fac=factors(h,p);if(!fac)continue;
  if(!rr.length){const odd=fac.pieces.find(f=>(f.length-1)%2);if(odd){inert={prime:j,oddIrreducible:odd.map(Number)};break;}continue;}
  if(fac.pieces.length<=6)split.push({p,rr,...fac});
 }
 if(inert)return {irreducible:inert};
 split.sort((a,b)=>a.pieces.length-b.pieces.length||Number(a.p-b.p));if(!split.length)return {unresolved:true};
 for(const {p,rr,f,pieces} of split.slice(0,3)){
  const P=poly(p),idem=pieces.map((g,i)=>{
   let A=[1n];for(let j=0;j<pieces.length;j++)if(j!==i)A=P.mul(A,pieces[j]);
   return P.rem(P.mul(A,P.pow(P.rem(A,g),p**BigInt(g.length-1)-2n,g)),f);
  });
  for(let mask=0;mask<2**(pieces.length-1);mask++){let z=[];
   for(let i=0;i<pieces.length;i++)z=P.plus(z,P.scale(idem[i],rr[(mask>>i)&1]));
   let m=p;
   for(let step=0;step<12&&m.toString(2).length<=maxBits;step++){
    const a=Array.from({length:d},(_,i)=>rational(z[i]||0n,m));if(a.every(Boolean)){
      const b=a.reduce((l,[u,v])=>l/gcd(l,v)*v,1n),w=K.fromCoefficients(a.map(([u,v])=>u*(b/v)),b);
      if(K.zero(K.add(K.sub(K.mul(w,w),K.mul(K.F(e),w)),K.O)))return {p:Number(p),bits:m.toString(2).length,root:w.a.map(q=>q.toString()+'/'+w.b)};
    }
    const n=m*m,R=poly(n),N=R.mon(h.map(s=>mod(s,n))),F=R.plus(R.plus(R.rem(R.mul(z,z),N),z,-E),[1n]);
    z=R.plus(z,R.scale(R.rem(R.mul(F,R.plus(R.scale(z,2n),[-E])),N),-inverse(disc,n)));m=n;
   }
  }
 }
 return {unresolved:true};
}
module.exports={splitQuad};
