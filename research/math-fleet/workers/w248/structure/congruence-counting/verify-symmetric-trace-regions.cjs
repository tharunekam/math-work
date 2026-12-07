'use strict';

function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function bezout(a,b){
  if(!b)return [a,1,0];
  const [d,x,y]=bezout(b,a%b);return [d,y,x-Math.floor(a/b)*y];
}
function mod(x,n){return (x%n+n)%n;}
function exactSingleton(n,delta){
  const seen=new Set(),sizes=Array(n).fill(0);
  for(let a=0;a<n;a++)for(let c=0;c<n;c++){
    const [h,v,w]=bezout(a,c);
    if(gcd(h,n)!==1)continue;
    const scale=mod(bezout(h,n)[1]*delta,n);
    for(let k=0;k<n;k++){
      const b=mod(-scale*w+k*a,n),d=mod(scale*v+k*c,n),t=(a+d)%n;
      let choices;
      if(c===0) choices=[[a,b,c,d],[b,-a,d,0]];
      else if(gcd(c,n)>1) choices=[[a,b,c,d],[a,b+a,c,d+c]];
      else choices=[0,1,-1].filter(i=>mod(d+i*c,n)!==0).slice(0,2)
                             .map(i=>[a,b+i*a,c,d+i*c]);
      if(choices.length!==2)throw Error('two targets');
      for(const [u,v,w,z] of choices){
        if(mod(u*z-v*w,n)!==delta)throw Error('determinant');
        const key=((((t*n+mod(u,n))*n+mod(v,n))*n+mod(w,n))*n+mod(z,n));
        if(seen.has(key))throw Error('overlap in affine trace');
        seen.add(key);
      }
      sizes[t]++;
    }
  }
  return {n,delta,sizes,matched:seen.size/2};
}

function multi(p,delta){
 if(p<5 || Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))throw Error('nonprime');
 const squares=new Set(Array.from({length:p},(_,x)=>x*x%p));
 const D=[],blocked=new Set();
 for(let t=0;t<p;t++){
   if(blocked.has(t)||squares.has(mod(t*t-4*delta,p)))continue;
   for(const y of D)for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j){
     const c=mod((t-y)*bezout(mod(j-i,p),p)[1],p);
     for(let k=0;k<4;k++)if(k!==i&&k!==j)blocked.add(mod(y+(k-i)*c,p));
   }
   D.push(t);
 }
 const occupied=new Set(D);
 for(let c=1;c<p;c++){
   if(occupied.has(mod(c+delta*bezout(c,p)[1],p)))throw Error('triangular trace');
   const assigned=new Set(D);
   for(const t of D){
     const dest=mod(t+(occupied.has(mod(t+c,p))?-c:c),p);
     if(assigned.has(dest))throw Error('trace-strip overlap');
     assigned.add(dest);
   }
 }
 return {p,delta,traces:D,matrices:p*(p-1)*D.length};
}

function symmetric(p,delta){
 const sq=new Set(Array.from({length:p},(_,i)=>i*i%p)), D=new Set(), forbidden=new Set();
 const inverses=Array.from({length:7},(_,i)=>i===3?0:bezout(mod(i-3,p),p)[1]);
 function others(x,y) {
   const out=new Set();
   for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j){
     const c=mod((y-x)*inverses[j-i+3],p);
     for(let k=0;k<4;k++)if(k!==i&&k!==j)out.add(mod(x+(k-i)*c,p));
   }
   return out;
 }
 for(let x=1;x<p/2;x++){
   const v=p-x;
   if(sq.has(mod(x*x-4*delta,p))||forbidden.has(x)||forbidden.has(v))continue;
   const both=others(x,v);
   if([...both].some(y=>D.has(y)))continue;
   for(const t of [x,v]){
     for(const y of D)for(const z of others(y,t))forbidden.add(z);
     D.add(t);
   }
 }
 for(let c=1;c<p;c++){
   const ext=new Set();
   for(const t of D){
     if(!D.has(mod(-t,p)))throw Error('asymmetry');
     const shift=D.has(mod(t+c,p))?-1:1;
     const target=mod(t+shift*c,p);
     if(D.has(target)||ext.has(target))throw Error('failed injection');
     const opp=mod(-t+(D.has(mod(-t-c,p))?-1:1)*(-c),p);
     if(opp!==mod(-target,p))throw Error('projective sign');
     ext.add(target);
   }
 }
 return {p,delta,traces:[...D].sort((a,b)=>a-b),signed:p*(p-1)*D.size,projective:p*(p-1)*D.size/2};
}
const primes=[5,7,11,13,17,23,31,43,59,79,101,127,193,257,383,521,769,1009,2003,4001,8009,16001];
const result=primes.flatMap(p=>{
 if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))throw Error('modulus '+p);
 return [symmetric(p,1),symmetric(p,2)];
});
if(require.main===module)console.log(JSON.stringify(result));
