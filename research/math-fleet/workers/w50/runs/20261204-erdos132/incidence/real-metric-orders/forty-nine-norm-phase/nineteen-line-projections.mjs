import {pathToFileURL} from 'node:url';
function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function fourProjection(n){const F=field7(),V=[...Array(49).keys()],hs=[1,2,3,4,5,6],g=[1,3].map(h=>V.filter(u=>F.norm(u)===h)),C=hs.map(h=>V.find(u=>F.norm(u)===h)),mg=Math.ceil(n/7),shift=2*mg*n-7*mg**2,rem=n-7*mg,T=n*n+7*n-8*shift,min=n%7*Math.ceil(n/7)**2+(7-n%7)*Math.floor(n/7)**2-shift,max=T-4*min;
const key=(u,v,w)=>u*65536+(v+100)*256+w+100;
const cc=new Map;function rec(a,b){if(a.length<6){for(let k=Math.max(0,b-7*(6-a.length));k<=Math.min(7,b);k++)rec(a.concat(k),b-k);return}if(b<0||b>7)return;a=a.concat(b).map(k=>k-mg);const q=[0,1,2].map(j=>a.reduce((s,x,i)=>s+x*a[(i+j)%7],0));if(q[0]<=max-3*min)cc.set(key(...q),q)}rec([],n);
const A=[...cc.values()].sort((a,b)=>a[0]-b[0]);const two=new Set,by=new Map;for(const [i,b,c]of A)for(const [j,d,e]of A){const z=i+j;if(z>max-2*min)break;let K=key(z,b+d,c+e);if(!two.has(K)){two.add(K);if(!by.has(z))by.set(z,[]);by.get(z).push([b+d,c+e])}}
const coefficients=g.map(H=>[0,1,2].map(j=>C.map(d=>H.filter(u=>F.dot(u,d)===j).length)));
const mem=new Map;function has(t){const [z,a,b]=t,k=key(...t);if(mem.has(k))return mem.get(k);for(const [m,arr]of by){if(m>z/2||!by.has(z-m))continue;for(const [x,y]of arr)if(Math.abs(a-x)<=z-m&&Math.abs(b-y)<=z-m&&two.has(key(z-m,a-x,b-y))){mem.set(k,true);return true}}mem.set(k,false);return false}
function check(E){const queries=coefficients.map(H=>H.map((c,j)=>(j===0?4*n:0)-4*shift+c.reduce((s,x,i)=>s+x*E[i+1],0)));return {queries,ok:queries.every(has)}}
return {check,n,one:A.length,numPair:two.size,shift,min,max,T}}
function possibleSpectra19(U,S){let profiles=[];for(let d=1;d<=6;d++){const E=[0,...[1,2,3,4,5,6].map(h=>20*(U.includes(h)?1:2)-(h===d?15:0))];
 function go(i,k){if(i===6){E[i]+=k;const q=S.check(E);if(q.ok)profiles.push({E:E.slice(),d});E[i]-=k;return}for(let j=0;j<=k;j++){E[i]+=j;go(i+1,k-j);E[i]-=j}}go(1,6)}return profiles}
export {field7,fourProjection};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
const tabs=fourProjection(19),cases={};for(const U of [[1,2,3],[1,2,4],[1,3,4],[2,3,4]])cases[U.join('')]=possibleSpectra19(U,tabs);if([cases['123'].length,cases['124'].length,cases['134'].length,cases['234'].length].join(',')!=='0,0,36,0'||cases['134'].some(q=>q.d!==6))throw Error('count');console.log(JSON.stringify({rowProfiles:tabs.one,twoRowProfiles:tabs.numPair,cases},null,2));

}
