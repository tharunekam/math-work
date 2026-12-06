'use strict';
function finiteTwoCenter(n){
 const mod=x=>(x%n+n)%n;
 const key=v=>{const c=v.map(mod),neg=c.map(i=>mod(-i)),code=a=>a.reduce((s,t)=>n*s+t,0);return Math.min(code(c),code(neg));};
 const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],V=[1,-1,0,1],marks=[S,T,V];
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h].map(mod);
 const mats=[I],lookup=new Map([[key(I),0]]),right=[];
 for(let i=0;i<mats.length;i++){let row=[];for(const t of marks){let a=mul(mats[i],t),k=key(a);if(!lookup.has(k)){lookup.set(k,mats.length);mats.push(a);}row.push(lookup.get(k));}right.push(row);}
 const centerDist=mats.map(()=>Infinity),front=[];
 for(let z=0;z<n;z++)for(let e of [1,-1])if(mod(z*z-e)===0){let k=lookup.get(key([z,0,0,e*z]));if(centerDist[k]!==0){front.push(k);centerDist[k]=0;}}
 for(let i=0;i<front.length;i++)for(let j of right[front[i]])if(centerDist[j]===Infinity){centerDist[j]=centerDist[front[i]]+1;front.push(j);}
 if(front.length!==mats.length)throw Error('incomplete group');
 const left=mats.map(a=>[S,T].map(t=>lookup.get(key(mul(t,a)))));
 const close=(i,j)=>i===j||right[i].includes(j);
 let tested=0,saturated=0,largest=0;
 for(let a=0;a<mats.length;a++){
  let skip=new Set([a,...right[a],...right[a].flatMap(i=>right[i])]);
  let sa=left[a].map(v=>close(v,a));
  for(let b=a+1;b<mats.length;b++){if(skip.has(b))continue;tested++;
   if(!sa[0]&&!close(left[a][0],b)||!sa[1]&&!close(left[a][1],b))continue;
   if(!left[b].every(v=>close(v,a)||close(v,b)))continue;
   saturated++;largest=Math.max(largest,centerDist[a],centerDist[b]);
  }
 }
 if(largest>7)throw Error('two-center normalizer violation');
 return {n,order:mats.length,tested,saturated,largest};
}
function arithmetic(){
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],trace=a=>a[0]+a[3],S=[0,-1,1,0],T=[1,1,0,1],R=mul(S,T),I=[1,0,0,1],D=[1,0,0,-1],T2=mul(T,T);
 const inv=([a,b,c,d])=>{const det=a*d-b*c;return [d/det,-b/det,-c/det,a/det];};
 let level=[I],seen=new Map([[I.join(),I]]);
 for(let i=0;i<8;i++){const next=[];for(const a of level)for(const t of [S,T,inv(T)]){let b=mul(a,t);if(!seen.has(b.join())){seen.set(b.join(),b);next.push(b);}}level=next;}
 let cases=0;
 for(const h of seen.values())for(const flip of [I,D])for(const e of [1,2]){
  const m=mul(flip,h),u=mul(mul(inv(m),e===1?R:mul(R,R)),m),v=mul(mul(inv(m),T2),m);
  if(trace(u)!==(e===1?1:-1)||trace(v)!==2||trace(mul(u,v))-trace(u)!==2)throw Error('trace triple');
  const vals=[v[0]-1,v[1],v[2],v[3]-1],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  if(vals.reduce(gcd,0)!==2)throw Error('primitive shear content');
  cases++;
 }
 return cases;
}
function verify(){return {conjugationCases:arithmetic(),levels:[19,21,23].map(finiteTwoCenter)};}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};