function replay(old) {
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const rat=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
 const choose=(n,k)=>{let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
 const fact=n=>{let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v};
 const check=(x,msg)=>{if(!x)throw Error(msg)};
 const edges=[3,5,9,6,10,12];let supports=0,admissible=0,stars=0,triangles=0;
 for(let mask=0;mask<64;mask++){
  supports++;let es=edges.filter((_,i)=>mask>>i&1);
  if(es.some(a=>es.some(b=>(a&b)===0)))continue;
  admissible++;let common=es.reduce((a,b)=>a&b,15),union=es.reduce((a,b)=>a|b,0);
  if(common)stars++;else{check([7,11,13,14].includes(union),"not triangle");triangles++}
 }
 function witness(q,r){
  let sets=[], next=0;const group=n=>Array.from({length:n},()=>next++);
  if(q>=3*r){sets=[group(r),group(r),group(r)]}
  else {let a=Math.floor(r/2),A=group(r-a),B=group(a),C=group(a);
    sets=[[...A,...B],[...A,...C],[...B,...C,...group(r-2*a)],group(r)]}
  check(next<=q,"capacity");check(sets.every(s=>s.length===r&&new Set(s).size===r),"size");return sets;
 }
 let witnesses=0, pairs=0;
 for(let r=3;r<=40;r++)for(let q=Math.ceil(5*r/2);q<=3*r+3;q++){
  let sets=witness(q,r);witnesses++;
  for(let u=0;u<q;u++)for(let v=u+1;v<q;v++){
   check(sets.some(s=>!s.includes(u)&&!s.includes(v)),"uncovered");pairs++;
  }
 }
 let comparisons=[];
 for(let row of old.rows){
  let {k,r,q}=row;if(q<Math.ceil(5*r/2))continue;
  let t=q>=3*r?3:4;let den=BigInt(q)**BigInt(r),num=(choose(q,r)-BigInt(t))*fact(r);
  let [a,b]=row.exact.map(BigInt);let gain=rat(num*b-a*den,den*b);check(gain[0]>0n,"not strict");
  comparisons.push({k,r,q,repairs:t,exactRestricted:rat(num,den).map(String),prior:row.exact,gain:gain.map(String)});
 }
 return {supports,admissible,stars,triangles,witnesses,pairs,comparisons};
}
if(typeof require!=="undefined"&&require.main===module){const fs=require("fs");const path=require("path");console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(path.join(__dirname,"occupancy-exact-omitted-pair-repair-20261211-receipt.json"),"utf8"))),null,2));}
