function sieve216(S,O,prof,radius){
 const N=S.length,weights=[],gcd=(a,b)=>b?gcd(b,a%b):a;
 for(let a=-radius;a<=radius;a++)for(let b=-radius;b<=radius;b++)for(let m=-radius;m<=radius;m++)for(let h=-radius;h<=radius;h++)for(let c=0;c<=radius;c++){
   if([a,b,m,h,c].reduce((x,y)=>gcd(x,Math.abs(y)),0)!==1)continue;weights.push([a,b,m,h,c]);}
 weights.sort((p,q)=>p.reduce((s,x)=>s+Math.abs(x),0)-q.reduce((s,x)=>s+Math.abs(x),0));
 const cache=S.map((x,i)=>weights.map(([a,b,m,h,c])=>{
   const bound=a*x.d+b*(x.inc[0]+x.inc[1])+4*m*x.inc[1]+2*(h+c)*x.h;
   const min=O[i].map(row=>!row.length?10000:row.reduce((s,v)=>Math.min(s,a*v.a+b*v.b+m*v.m+h*v.h+c*(2*v.a*v.h+(!v.a&&!v.b?Math.max(0,v.h-Math.floor(x.d/2)):0))),10000));
   return {bound,min};}));
 const good=[],cuts=[];
 for(const P of Object.values(prof).flat()){const ids=[...new Set(P)],mult=ids.map(i=>P.filter(x=>x===i).length);let cut=null;
 outer:for(let i of ids)for(let k=0;k<weights.length;k++){const {bound,min}=cache[i][k];let sum=0;for(let j=0;j<ids.length;j++)sum+=(mult[j]-(ids[j]===i))*min[ids[j]];if(sum>bound){cut=[i,k,sum,bound];break outer;}}
 if(cut)cuts.push([P,cut]);else good.push(P);}
 return {weights,good,cuts};
}
