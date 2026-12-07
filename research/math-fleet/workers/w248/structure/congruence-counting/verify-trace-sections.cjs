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

function main(){
 const single=[];
 for(let n=3;n<=59;n++){
   for(let d=1;d<n;d++)if(gcd(d,n)===1&&(n<=15||d===1||d===n-1))
     single.push(exactSingleton(n,d));
 }
 const primes=[5,7,11,13,17,23,31,43,59,79,101,127,193,257,383,521,769,1009,2003,4001];
 return {single,multiple:primes.flatMap(p=>[multi(p,1),multi(p,2)])};
}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={exactSingleton,multi,main};
