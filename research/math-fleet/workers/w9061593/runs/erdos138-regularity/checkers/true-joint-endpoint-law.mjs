// Compare exact complete averages in the group ring before evaluating any root.
// Counts may be negative because every value is the actual real signal.
function run(){
 const mod=(x,p)=>(x%p+p)%p;let samples=0,layouts=0,norms=0,nonconstant=0,shifted=0;
 for(const [p,n,L] of [[3,1,1],[5,1,2],[5,2,1],[7,2,2],[7,3,1]]){
  const m=n+1,dim=1<<m,sz=2*L,small=1<<n,card=Array.from({length:dim},(_,j)=>j.toString(2).replaceAll('0','').length);
  let fact=[1];for(let i=1;i<=m;i++)fact[i]=fact[i-1]*i%p;const inv=fact.map(a=>{for(let x=1;x<p;x++)if(x*a%p===1)return x;throw Error('factorial');});
  for(let seed=0;seed<5;seed++){const c=Array.from({length:small},(_,i)=>(i*i+2*seed+i*seed+1)%p),P=Array.from({length:dim},()=>Array(m+1).fill(0));
   for(let v=0;v<small;v++){const T=2*v+1,d=card[T];for(let U=0;U<dim;U++)if((U&T)===U)P[U][d]=mod(P[U][d]+c[v]*inv[d]*((d-card[U])%2?-1:1),p);}
   const q=1+seed%(p-1),start=Array.from({length:m},(_,i)=>i?(i*seed+2*i)%p:0),f=Array.from({length:p},(_,i)=>(2*i*i+seed*i+seed+1)%3-1);
   const left=Array(p).fill(0),right=Array(p).fill(0);
   for(let w=0;w<sz**(2*m);w++){let k=w,l=[],r=[];for(let i=0;i<m;i++){l[i]=k%sz;k=Math.floor(k/sz);r[i]=k%sz;k=Math.floor(k/sz);}
    const h=r.map((v,i)=>mod(start[i]+q*(v-l[i]),p));let mu=0;for(let S=0;S<small;S++){let term=c[S];for(let i=0;i<n;i++)if((S>>i)&1)term=mod(term*h[i+1],p);mu=mod(mu+term,p);}
    const offset=q*l.slice(1).reduce((a,b)=>a+b,0);if(offset%p)shifted++;
    for(let t=0;t<p;t++){const x=mod(t+q*l[0],p),y=h[0];let u=1;for(let S=0;S<small;S++){let dx=0;for(let i=0;i<n;i++)if((S>>i)&1)dx+=h[i+1];u*=f[mod(x+dx,p)]*f[mod(x+y+dx,p)];}
     left[mod(mu*y,p)]+=u; let val=1,phase=0;for(let U=0;U<dim;U++){let a=t;for(let i=0;i<m;i++)a+=(U>>i)&1?start[i]+q*r[i]:q*l[i];a=mod(a,p);let e=0;for(let d=m;d>=0;d--)e=mod(e*a+P[U][d],p);val*=f[a];phase=mod(phase+e,p);}right[phase]+=val;samples++;}
    layouts++;
   }
   if(left.some((v,i)=>v!==right[i]))throw Error('joint sampling law');if(left.slice(1).some(a=>a!==left[0]))nonconstant++;norms++;
  }
 }return {samples,layouts,norms,nonconstant,shifted};
}
console.log(JSON.stringify(run()));
