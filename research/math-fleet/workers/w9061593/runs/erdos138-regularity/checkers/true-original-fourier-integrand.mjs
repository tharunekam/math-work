// Real original marks times exact cyclic additive characters, coded as pairs
// of an integer coefficient and a prime-field exponent.
function check(){
const mod=(a,p)=>(a%p+p)%p;let windows=0,vertices=0,repeated=0,nonzero=0,zero=0,wrapped=0;
for(const p of [3,5,7,11,17])for(let n=1;n<=Math.min(4,p-2);n++){
 const m=n+1,dim=1<<m,small=1<<n,bt=Array.from({length:dim},(_,i)=>i.toString(2).replaceAll('0','').length),fac=[1];
 for(let d=1;d<=m;d++)fac[d]=mod(fac[d-1]*d,p);
 const inv=fac.map(k=>{for(let x=1;x<p;x++)if(x*k%p===1)return x;throw Error('factorial');});
 for(let s=0;s<14;s++){
  const c=Array.from({length:small},(_,i)=>mod(s+i*i*(s+1)+1,p)),P=Array.from({length:dim},()=>Array(m+1).fill(0));
  for(let S=0;S<small;S++){let T=2*S+1,k=bt[T];for(let U=0;U<dim;U++)if((T&U)===U)P[U][k]=mod(P[U][k]+((k-bt[U])%2?-1:1)*c[S]*inv[k],p);}
  const f=Array.from({length:p},(_,x)=>s%3===0?(x+s)%3-1:((x*x+x+s)%3===1?-1:1)),L=1+s%5,q=1+s%(p-1),b=Array.from({length:m},(_,i)=>i?mod(i*i+3*s*i,p):0);
  for(let z=0;z<48;z++){
   const a=mod(s+2*z,p),l=Array.from({length:m},(_,i)=>mod(z*(i+1)+i*s,2*L)),r=Array.from({length:m},(_,i)=>mod(z*z+3*s*(i+1)+i*i,2*L));
   const H=r.map((v,i)=>mod(b[i]+q*(v-l[i]),p)),x=mod(a+q*l.reduce((a,b)=>a+b,0),p),y=H[0];
   let mu=0,d0=1,d1=1;for(let S=0;S<small;S++){let prod=1,shift=0;for(let i=0;i<n;i++)if((S>>i)&1){prod=mod(prod*H[i+1],p);shift+=H[i+1];}
     mu=mod(mu+c[S]*prod,p);d0*=f[mod(x+shift,p)];d1*=f[mod(x+y+shift,p)];}
   let mass=1,ex=0;const image=new Set();for(let U=0;U<dim;U++){let x0=x,offset=a,total=0;for(let i=0;i<m;i++){
     if((U>>i)&1){x0+=H[i];offset+=b[i];total+=r[i];}else total+=l[i];}
     if(total>m*(2*L-1)||mod(x0,p)!==mod(offset+q*total,p))throw Error('physical recenter');
     if(offset+q*total>=p)wrapped++;const t=mod(x0,p);image.add(t);mass*=f[t];let val=0;for(let j=m;j>=0;j--)val=mod(val*t+P[U][j],p);ex=mod(ex+val,p);vertices++;}
   if(d0*d1!==mass||mod(mu*y,p)!==ex)throw Error('Fourier square');windows++;if(mass===0)zero++;else nonzero++;if(image.size<dim)repeated++;
  }
 }
}return {windows,vertices,repeated,nonzero,zero,wrapped};
}console.log(JSON.stringify(check()));
