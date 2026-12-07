'use strict';
function allForms(n,lambda,nearPrime=0){
 const mod=x=>(x%n+n)%n,gcd=(a,b)=>b?gcd(b,a%b):a;
 const code=v=>v.reduce((s,x)=>s*n+mod(x),0),project=v=>Math.min(code(v),code(v.map(x=>-x)));
 const mat=[],lookup=new Map;
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let d=0;d<n;d++){
   if(mod(a*d-b*c)!==1)continue;let v=[a,b,c,d],key=project(v);
   if(!lookup.has(key)){lookup.set(key,mat.length);mat.push(v);}
 }
 const edges=mat.map(([a,b,c,d])=>[[a,b,c,d],[a,b+a,c,d+c],[a,b-a,c,d-c],
    [a+c,b+d,c,d],[a-c,b-d,c,d],[b,-a,d,-c],[-c,-d,a,b]].map(v=>lookup.get(project(v))));
 let checks=0,sources=0,matched=0,max=0,failures=[];
 for(let u=0;u<n;u++)for(let v=0;v<n;v++)for(let w=0;w<n;w++)for(let z=0;z<n;z++){
   let F=[u,v,w,z];if(gcd(n,gcd(gcd(u,v),gcd(w,z)))!==1||code(F)!==project(F))continue;
   if(nearPrime&&(u%nearPrime||w%nearPrime||z%nearPrime||!(v%nearPrime)))continue;
   const X=[];
   for(let i=0;i<mat.length;i++){
     let [a,b,c,d]=mat[i],t=mod(u*a+v*c+w*b+z*d);if(t===lambda||t===n-lambda)X.push(i);
   }
   const mate=new Int32Array(mat.length),visit=new Int32Array(mat.length);mate.fill(-1);let stamp=0,size=0;
   function extend(i){
     for(const j of edges[X[i>>1]])if(visit[j]!==stamp){
       visit[j]=stamp;if(mate[j]===-1||extend(mate[j])){mate[j]=i;return true;}
     }return false;
   }
   for(let i=0;i<2*X.length;i++){stamp++;if(extend(i))size++;}
   checks++;sources+=X.length;matched+=size;max=Math.max(max,X.length);if(size!==2*X.length){failures.push([F,X.length,size]);}
 }
 return {n,lambda,nearPrime,checks,sources,matched,max,failures};
}
function check(){
 const cases=[[8,1,2],[9,1,3],[25,1,5],[10,1,0],[10,2,0],[12,1,0],[15,1,0]];
 const large=cases.map(args=>allForms(...args));
 if(large.some(r=>r.failures.length || r.matched!==2*r.sources)||large.reduce((s,r)=>s+r.checks,0)!==45379)throw Error('affine section');
 const small=[2,3,4,5,6].flatMap(n=>Array.from({length:Math.floor(n/2)+1},(_,i)=>allForms(n,i)));
 return {large,small};
}
if(require.main===module)console.log(JSON.stringify(check()));
module.exports={allForms,check};
