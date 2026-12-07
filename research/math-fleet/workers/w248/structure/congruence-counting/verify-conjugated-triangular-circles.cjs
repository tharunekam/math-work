'use strict';
const {triangularDistances}=require('./conjugated-triangular-distances.cjs');
const {midpointDistances}=require('./direct-projective-midpoint-distances.cjs');
function controls(){let physical=[],conjugated=[];
 for(let n=4;n<=47;n++){const C=9+n%14,mod=x=>(x%n+n)%n,neg=x=>x?n-x:0,
 key=([a,b,c,d])=>Math.min(((a*n+b)*n+c)*n+d,((neg(a)*n+neg(b))*n+neg(c))*n+neg(d));const U=[],iv=[];
 for(let w=1;w<=n/2;w++)for(let k=1;k<n;k++)if(w*k%n===1){U.push(w);iv.push(k);break;}
 const z=triangularDistances(n,C,U),I=[1,0,0,1],D=new Map([[key(I),0]]);let f=[I];
 for(let h=1;h<=C&&f.length;h++){const next=[];for(const [a,b,c,d]of f)for(const r of [[b,-a,d,-c],[a,a+b,c,c+d],[a,b-a,c,d-c]]){const x=r.map(mod),k=key(x);if(!D.has(k)){D.set(k,h);next.push(x);}}f=next;}
 for(let j=0;j<U.length;j++)for(let b=0;b<n;b++)if((D.get(key([iv[j],b,0,U[j]]))??null)!==z.cosets[j].heights[b])throw Error('direct projective circle');
 physical.push({n,C,cosets:U.length,physicalPoints:n*U.length,visited:D.size});
 }
 for(let n=4;n<=31;n++){const mod=x=>(x%n+n)%n,mul=([a,b,c,d],[e,f,g,h])=>[mod(a*e+b*g),mod(a*f+b*h),mod(c*e+d*g),mod(c*f+d*h)],C=7+n%10;for(const A of [[1,0,1,1],[1,1,2,3],[1,0,-2,1]]){const [a,b,c,d]=A,B=[d,-b,-c,a],U=[];for(let w=1;w<n&&U.length<3;w++)for(let v=1;v<n;v++)if(w*v%n===1){U.push([w,v]);break;}const z=triangularDistances(n,C,U.map(x=>x[0]),A),M=[];for(const [w,v]of U)for(let e=0;e<n;e++)M.push(mul(mul(B,[v,e,0,w]),A));const t=midpointDistances(n,C,M),expected=z.cosets.flatMap(q=>q.heights);if(t.results.some((q,i)=>q.distance!==expected[i]))throw Error('marked circle');conjugated.push({n,cap:C,chart:A,points:expected.length});}}
 return {physical,conjugated};}
if(require.main===module)console.log(JSON.stringify(controls()));module.exports={controls};
