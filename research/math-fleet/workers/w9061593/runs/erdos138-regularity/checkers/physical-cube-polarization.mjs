// Test the same fixed corner-polynomial coefficient table over all placements.
// Includes repeated, negative and zero finite-field directions.
function run(){
 let points=0,terms=0,collisions=0,allzero=0,degree=0;
 const mod=(x,p)=>(x%p+p)%p;
 for(const p of [5,7,11,17])for(let n=0;n<=Math.min(5,p-1);n++){
   const count=1<<n, bits=Array.from({length:count},(_,i)=>i.toString(2).replaceAll('0','').length);
   const fac=[1];for(let i=1;i<=n;i++)fac.push(mod(fac[i-1]*i,p));const inv=fac.map(v=>{for(let i=1;i<p;i++)if(v*i%p===1)return i;throw Error('factorial');});
   for(let seed=0;seed<8;seed++){
     const c=bits.map((v,i)=>mod(3*i*i+v*seed+seed+1,p)),P=Array.from({length:count},()=>Array(n+1).fill(0));
     for(let T=0;T<count;T++)for(let U=0;U<count;U++)if((U&T)===U){let k=bits[T],sg=(k-bits[U])%2?-1:1;
       P[U][k]=mod(P[U][k]+sg*c[T]*inv[k],p);terms++;}
     for(let k=0;k<40;k++)for(let a=0;a<p;a++){
       const h=Array.from({length:n},(_,j)=>k===0?0:mod((k+j*3)*(seed+1)+j*j,p));let lhs=0,rhs=0;const vertices=new Set();
       for(let T=0;T<count;T++){let q=1,x=a;for(let j=0;j<n;j++)if((T>>j)&1){q=mod(q*h[j],p);x=mod(x+h[j],p);}
         vertices.add(x);lhs=mod(lhs+c[T]*q,p);let y=0;for(let d=n;d>=0;d--)y=mod(y*x+P[T][d],p);rhs=mod(rhs+y,p);}
       if(lhs!==rhs)throw Error('physical cube');points++;if(vertices.size<count)collisions++;if(!h.some(x=>x))allzero++;degree=Math.max(degree,n);
     }
   }
 }return {points,terms,collisions,allzero,degree};
}
console.log(JSON.stringify(run()));
