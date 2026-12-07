'use strict';
function choose(n,k){if(n<k)return 0n;let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n+1-i)/BigInt(i);return a}
function sets(n,k){const a=[];for(let x=0;x<2**n;x++){let y=x,j=0;while(y){y&=y-1;j++}if(j===k)a.push(x)}return a}
function verify(){
  let state=937127n;const random=()=>{state=(1664525n*state+1013904223n)&4294967295n;return Number(state)};
  let samples=0,pair_checks=0,seven_samples=0,positive_stars=0;const cases=[];
  for(let n=7;n<=14;n++){
    const pairs=sets(n,2),triples=sets(n,3),sevens=sets(n,7),pairTriples=pairs.map(p=>triples.filter(t=>(p&t)===p));
    const central=sevens.map(S=>pairs.filter(p=>(p&S)===p));
    let total=0n,totalPairs=0n;
    for(let scenario=0;scenario<20;scenario++){
      const F=new Set(triples.filter(t=>{
        if(scenario===0)return false;if(scenario===1)return true;
        if(scenario===2){const c=[0,0,0];for(let i=0;i<n;i++)if(t&(1<<i))c[i%3]++;return c.every(x=>x===1)||c.some((x,i)=>x===2&&c[(i+1)%3]===1)}
        if(scenario===3)return (t&3)===3;return random()%100<5+5*(scenario-4);
      }));
      const deg=pairTriples.map(ts=>ts.reduce((z,t)=>z+Number(F.has(t)),0));
      if(deg.reduce((a,b)=>a+b,0)!==3*F.size)throw Error('edge incidence');
      const alt=deg.reduce((a,d)=>a+choose(d,5),0n),alt2=deg.reduce((a,d)=>a+choose(d,2),0n)*choose(n-4,3);
      let direct=0n,direct2=0n;
      for(let j=0;j<sevens.length;j++){const S=sevens[j];for(const p of central[j]){
        let q=S^p,h=0;while(q){const v=q&-q;if(F.has(p|v))h++;q^=v}
        if(h===5)direct++;direct2+=choose(h,2);
      }}
      if(alt!==direct||alt2!==direct2)throw Error('finite induced incidence');
      if(21n*choose(n,7)!==choose(n,2)*choose(n-2,5))throw Error('sample denominator');
      const e=BigInt(F.size),c=choose(n,3),b=21n*choose(n,7),m=BigInt(n-2);
      if((direct*m+10n*b)*c**5n<e**5n*b*m)throw Error('normalized Jensen');
      if(9n*e>=5n*c){
        // 7290v=500u. Compare 21u p^5 -210v p^2 with the true sample mean plus 210u/m.
        const u=7290n,v=500n,z=choose(n,7);
        const left=(21n*u*e**5n-210n*v*e**2n*c**3n)*z*m;
        const right=((u*direct-v*direct2)*m+210n*u*z)*c**5n;
        if(left>right)throw Error('mixed second and fifth moment');
      }
      samples++;pair_checks+=pairs.length;seven_samples+=sevens.length;if(direct>0n)positive_stars++;total+=direct;totalPairs+=direct2;
    }
    cases.push({n,families:20,seven_sets:sevens.length,total_stars:String(total),total_pairs_sharing_two:String(totalPairs)});
  }
  return {samples,pair_checks,seven_samples,positive_stars,cases};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
