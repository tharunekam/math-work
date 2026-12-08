function verify(){
 const add=(a,b)=>((a%3+b%3)%3)+3*((Math.floor(a/3)%3+Math.floor(b/3)%3)%3)+9*((Math.floor(a/9)+Math.floor(b/9))%3);
 const neg=a=>add(a,a), sub=(a,b)=>add(a,neg(b));
 const out=[];
 for(const c of [1,2]){
 const mul=(a,b)=>{
  let p=[0,0,0,0,0];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)p[i+j]+=(Math.floor(a/3**i)%3)*(Math.floor(b/3**j)%3);
  for(let i=4;i>=3;i--){p[i-2]+=p[i];p[i-3]+=c*p[i]}
  return p[0]%3+3*(p[1]%3)+9*(p[2]%3)
 };
 const sig=a=>add(a%3,add(mul(Math.floor(a/3)%3,4),mul(Math.floor(a/9),mul(4,4))));
 const square=Array.from({length:27},(_,i)=>mul(i,i));
 const point=(w,k)=>27*sub(w,square[k])+k;
 const orbitMap=new Map();
 for(let w=0;w<27;w++)for(let j=0;j<3;j++){
   const o=new Set();let w1=w,k1=j*9;
   for(let l=0;l<3;l++){for(let a=0;a<9;a++)o.add(point(w1,add(k1,a)));w1=sig(w1);k1=sig(k1)}
   const list=[...o].sort((a,b)=>a-b);orbitMap.set(list.join(","),list);
 }
 const os=[...orbitMap.values()];const union=new Set(os.flat());
 if(os.length!==33||union.size!==729||os.reduce((s,a)=>s+a.length,0)!==729)throw Error("partition");
 const large=os.filter(a=>a.length===27),small=os.filter(a=>a.length===9);
 if(large.length!==24||small.length!==9)throw Error("sizes");
 const cap=(points)=>{
  const S=new Set(points);
  for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
   const a=points[i],b=points[j];
   const z=27*neg(add(Math.floor(a/27),Math.floor(b/27)))+neg(add(a%27,b%27));
   if(S.has(z))return false;
  }
  return true
 };
 let largeSingles=large.filter(cap).length,largePairs=0,largeTriples=0,smallSingles=small.filter(cap).length,checked=0;
 for(let i=0;i<large.length;i++)for(let j=0;j<i;j++){if(cap([...large[i],...large[j]]))largePairs++;for(let k=0;k<j;k++){checked++;if(cap([...large[i],...large[j],...large[k]]))largeTriples++}}
 if(largeTriples!==0||checked!==2024)throw Error("unexpected survivor");
 out.push({c,small:small.length,large:large.length,smallSingles,largeSingles,largePairs,checked,largeTriples});
 }
 return out
}
console.log(JSON.stringify(verify(),null,2));
