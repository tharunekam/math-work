export function rayPairs(m) {
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const fold=n=>{let t=(n%m+m)%m;return Math.min(t,m-t);};
 const automorphisms=Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1);
 const survivors=[];
 let nonreal=0,inequalities=0;
 for(let a=1;a<m;a++)for(let b=1;b<m;b++)if(a!==b){
  nonreal++;let ok=true;
  for(const k of automorphisms){inequalities++;const d=fold(k*(a-b));if(fold(k*a)>d||fold(k*b)>d){ok=false;break;}}
  if(ok)survivors.push([a,b]);
 }
 return {m,nonreal_pairs:nonreal,automorphisms:automorphisms.length,comparisons:inequalities,survivors};
}
