// Exact all-dimensional finite face splitting, mixed slopes, and Taylor updates.
const mod=(x,p)=>(x%p+p)%p;
const bits=(s,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(s>>i)&1);
const assert=(x,s)=>{if(!x)throw Error(s)};
let faces=0,omissions=0,heights=0,jetChecks=0,powerChecks=0;
for(let n=1;n<=7;n++){
 const sets=Array.from({length:1<<n},(_,s)=>bits(s,n)),full=sets.length-1,p=65537n;
 for(let seed=0;seed<12;seed++){
  const c=sets.map((_,j)=>BigInt(3*j*j+7*j*seed+11)),a=sets[full].map(i=>BigInt(i+3+seed)),x=a.map((v,i)=>v+BigInt(i+2));
  const value=(y,z)=>{let v=0n;for(let S=0;S<=full;S++){let w=c[S]*(1n+BigInt(S+1)*z);for(const i of sets[S])w=w*y[i]%p;v=(v+w)%p;}return v;};
  const partition=(y,z)=>{let M=0n;const A=Array(n).fill(0n);
   for(let S=0;S<=full;S++){const sign=(n-sets[S].length)%2?-1n:1n;const t=sign*value(y.map((v,i)=>(S>>i)&1?v:a[i]),z);M=mod(M+t,p);
    if(S!==full){let i=0;while((S>>i)&1)i++;A[i]=mod(A[i]-t,p);}}
   assert(value(y,z)===mod(M+A.reduce((a,b)=>a+b,0n),p),'face partition');faces++;return {M,A};};
  const z=13n,z1=3n,z2=8n,v=partition(x,z);
  assert(mod((z2-z1)*v.M,p)===mod((z2-z)*partition(x,z1).M+(z-z1)*partition(x,z2).M,p),'authentic heights');heights++;
  for(let i=0;i<n;i++){const xx=[...x];xx[i]+=5n;assert(v.A[i]===partition(xx,z).A[i],'genuine omitted axis');omissions++;}
  const D=BigInt(1+seed%4),r=BigInt(2+seed%3),q=BigInt(seed+1),u=a.map(z=>z%7n),b=a.map((z,i)=>z+D*u[i]);
  const deriv=(S,y)=>{let v=0n;for(let T=0;T<=full;T++)if((T&S)===S){let w=c[T];for(const i of sets[T^S])w=w*y[i]%p;v=(v+w)%p;}return v;};
  const da=sets.map((_,T)=>deriv(T,a));
  for(let S=0;S<=full;S++){let known=0n;for(let T=0;T<=full;T++)if((T&S)===S){let w=q*D**BigInt(sets[T].length+1)*da[T];for(const i of sets[T^S])w=w*u[i]%p;known=(known+w)%p;}
    assert(q*(D*r)**BigInt(sets[S].length+1)*deriv(S,b)%p===r**BigInt(sets[S].length+1)*known%p,'Taylor scaling');jetChecks++;}
 }
}
for(let n=1;n<=12;n++)for(let seed=0;seed<16;seed++){
 const ds=Array.from({length:n-1},(_,i)=>BigInt((i*i+7*seed+i)%11)-5n);
 const diff=x=>{let v=0n;for(let S=0;S<1<<ds.length;S++){const I=bits(S,ds.length);let y=x;for(const i of I)y+=ds[i];v+=BigInt((ds.length-I.length)%2?-1:1)*y**BigInt(n);}return v;};
 let fact=1n;for(let j=2n;j<=BigInt(n);j++)fact*=j;
 const v=BigInt(seed-8);assert(diff(v)-diff(0n)===fact*ds.reduce((a,b)=>a*b,1n)*v,'mixed slope');powerChecks++;
}
console.log(JSON.stringify({faces,omissions,heights,jetChecks,powerChecks}));