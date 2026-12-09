// Independent explicit admissible pair extraction for 255 duplicate shifts.
const check=function(){
 const endpoint=192,f=[0n,1n];for(let i=2;i<=2*endpoint;i++)f.push(f.at(-1)+f.at(-2));
 const sample=[9n,14n,17n,22n,30n,59n];for(let t=6;t<=endpoint;t++){sample.push(f[t]**2n+f[2*t-1]);if(t%3===1)sample.push(f[t]**2n+f[2*t-3])}
 const slots=new Map(sample.map(d=>[d,[]]));let examined=0;
 for(let s=2;s<=2*endpoint;s++)for(let t=2;t<=endpoint;t++){if((f[s]&1n)===0n&&(f[t]&1n)===0n)continue;examined++;const d=f[s]+f[t]**2n;const a=slots.get(d);if(a)a.push([s,t])}
 const witnesses=sample.map(d=>{const a=slots.get(d);if(a.length!==2)throw Error("unexpected multiplicity "+d);return {shift:d.toString(),pairs:a}});
 return {sample:sample.length,examined_admissible_pairs:examined,exactly_two_in_index_box:witnesses.length,even:sample.filter(d=>!(d&1n)).length,odd:sample.filter(d=>d&1n).length,witnesses};
};
console.log(JSON.stringify(check(),null,2));
