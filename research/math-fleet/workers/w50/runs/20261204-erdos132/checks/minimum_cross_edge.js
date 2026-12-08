"use strict";
function replay(){
 const ck=(b,m)=>{if(!b)throw Error(m)},odd=n=>{if(n<0n)n=-n;if(n===0n)throw Error("zero");while(n%2n===0n)n/=2n;return n},band=n=>{while(n%4n===0n)n/=4n;return n},sqrt=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}};
 let tri=0,triples=0,line=0,squareclasses=0,outlier=0,rhombus=0,possible=[],pell=0;
 for(let i=0;i<=32;i++)for(let j=0;j<=32;j++){let a=2n**BigInt(i),b=2n**BigInt(j);if(a<=b+1n&&b<=a+1n){tri++;ck(a===b||(a===1n&&b===2n)||(a===2n&&b===1n),"minimum triangle")}}
 for(let i=0;i<22;i++)for(let j=i+1;j<22;j++)for(let k=j+1;k<22;k++){let a=2n**BigInt(i),b=2n**BigInt(j),c=2n**BigInt(k);triples++;ck(new Set([1n,odd(b-a),odd(c-a),odd(c-b)].map(String)).size>2||(j===i+1&&k===j+1),"line triple")}
 const T0=2n**32n;for(let j=-32;j<=32;j++){let b=3n*2n**BigInt(j+32);line++;ck([T0,2n*T0,4n*T0].every(a=>a!==b&&[1n,3n].includes(odd(a-b)))===(j===0),"second orbit")}
 const R=Array.from({length:65},(_,k)=>4n**BigInt(k+1)-1n);
 for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++){let v=R[i]*R[j],s=sqrt(v);squareclasses++;ck(s*s!==v,"squareclass collision")}
 for(let k=0;k<R.length;k++){let v=4n**BigInt(k)+2n;ck(band(v)!==9n&&band(R[k])!==9n&&(band(R[k])===band(v))===(k===0),"outlier");outlier++}
 for(let u=2n;u<=64n;u++){let a=1n,b=u;for(let k=0;k<=31;k++){ck(k%2===0?a%2n===1n:a%u===0n&&(a/u)%2n===1n,"Pell recurrence");pell++;[a,b]=[b,2n*u*b-a]}}
 const T=4n**8n,L=Array.from({length:17},(_,k)=>4n**BigInt(k)),M=new Map();
 for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++){let key=String(L[i]+L[j]);if(!M.has(key))M.set(key,[]);M.get(key).push([i,j])}
 for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++){let a=L[i],b=L[j];for(let [k,l] of M.get(String(a+b-3n*T))||[]){let c=L[k],d=L[l];rhombus++;ck([a,b].includes(4n*T)&&[c,d].includes(T),"base-four uniqueness");if((a-b)**2n+3n*(c-d)**2n===18n*T*(a+b)-81n*T*T)possible.push([i-8,j-8,k-8,l-8])}}
 ck(possible.length===2&&possible.every(v=>v[2]===0&&v[3]===0&&((v[0]===0&&v[1]===1)||(v[0]===1&&v[1]===0))),"rhombus");
 return {scope:"exact bounded corroboration, not a kernel verdict",minimum_triangles:tri,line_triples:triples,line_secondary_exponents:line,distinct_radicand_pairs:squareclasses,axis_outlier_cases:outlier,pell_recurrence_checks:pell,rhombus_radius_patterns:rhombus,possible_external_radius_exponents:possible,failures:0}
}
console.log(JSON.stringify(replay(),null,2));
