export function rankOneNormSieve(m, exponentList) {
const mod=(x,p)=>(x%p+p)%p;
const gcd=(x,y)=>y?gcd(y,x%y):x;
const pow=(x,n,p)=>{let v=1;for(;n;n=Math.floor(n/2),x=x*x%p)if(n%2)v=v*x%p;return v};
const split=[65551,71551];
const hs=Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1);
function start(p){
 if((p-1)%m||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))throw Error("bad split prime");
 let x;
 for(let t=2;t<p;t++){x=pow(t,(p-1)/m,p);if([2,3,5].every(d=>pow(x,m/d,p)!==1))break;}
 const z=Array.from({length:m},(_,i)=>pow(x,i,p)),gs=hs.map(h=>{
 const s=mod(1+2*(z[h*(m/5)%m]+z[mod(-h*(m/5),m)]),p), v=mod(1+2*z[h*(m/3)%m],p);
 return mod((1+s*v)*pow(4,p-2,p),p);});
 return (j,k)=>{
 let w=pow(2,20*j,p);
 for(let h=0;h<hs.length;h++)w=mod(w*mod(1-z[k*hs[h]%m]*pow(gs[h],j,p),p),p);
 return w;};
}
const checks=split.map(start), possible=[1,...Array.from({length:20},(_,i)=>3**(i+1)),...Array.from({length:10},(_,i)=>5**(i+1))], matches=[];
for(const j of exponentList)for(let k=0;k<m;k++){
 const vals=checks.map(f=>f(j,k));const candidates=possible.filter(z=>split.every((p,i)=>z%p===vals[i]));
 if(candidates.length>1)throw Error("ambiguous CRT");
 if(candidates.length)matches.push([j,k,candidates[0]]);
}
return {split,checked:exponentList.length*m,matches};
}
