function mod(x,p){return ((x%p)+p)%p}

function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}

function norm(z){return z[0]*z[0]+z[1]*z[1]}

function dist(a,b){return norm([a[0]-b[0],a[1]-b[1]])}

function reps(L){let S=[];for(let x=-Math.floor(Math.sqrt(L));x<=Math.sqrt(L);x++){let y=Math.sqrt(L-x*x);if(Number.isInteger(y)){S.push([x,y]);if(y)S.push([x,-y])}}return S}

function tag(z,p){return mod(z[0],p)+","+mod(z[1],p)}

function rect(T,ps){let corners=[];for(let p of ps){let S=[...new Map(T.map(z=>[tag(z,p),[mod(z[0],p),mod(z[1],p)]])).values()];if(S.length!==2||!norm(S[0])||!norm(S[1])||dist(S[0],S[1])%p===0)return null;
corners.push([mod(S[0][0]+S[1][0],p),mod(S[0][1]+S[1][1],p)])}return corners}

function makeA(ps,C){let P=ps.reduce((a,b)=>a*b,1),W=ps.map(p=>{let q=P/p,t=1;while(q*t%p!==1)t++;return q*t}),A=[[0,0]];for(let j=0;j<ps.length;j++){let [x,y]=C[j],w=W[j];A=A.concat(A.map(z=>[z[0]+w*x,z[1]+w*y]))}
return A.map(z=>z.map(x=>mod(x+Math.floor(P/2),P)-Math.floor(P/2)))}

function census(A,B,ps){let L=new Set(),m=[0,0],checks=0,sharp=0,tri=0,detSharp=0,P=ps.reduce((a,b)=>a*b,1),G=0,R=Math.max(...[...A,...B].map(norm));for(let side=0;side<2;side++)for(let a of (side?B:A)){let F=new Map();for(let b of(side?A:B)){let d=dist(a,b);if(!d||d%P)throw Error("bad edge");L.add(d);G=gcd(G,d);F.set(d,[...(F.get(d)||[]),b])}for(let T of F.values()){m[side]=Math.max(m[side],T.length);for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++)for(let p of ps){let d=dist(T[i],T[j]);if(tag(T[i],p)===tag(T[j],p)){if(d%(p**3))throw Error("cube");if(d%(p**4))sharp++}else if(d%p===0)throw Error("other");checks++}
for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++)for(let k=j+1;k<T.length;k++){let [x,y]=T[i],[u,v]=T[j],[w,z]=T[k],det=(u-x)*(z-y)-(v-y)*(w-x),D=1;for(let p of ps)D*=tag(T[i],p)===tag(T[j],p)&&tag(T[i],p)===tag(T[k],p)?p**3:p;if(!det||det%D)throw Error("det");tri++;if(Math.abs(det)===D)detSharp++}}}return {K:L.size,labels:[...L].sort((a,b)=>a-b),max:m,checks,sharp,tri,detSharp,gcd:G,R2:R,subperiod:R<P*P}}

function find(ps){let P=ps.reduce((a,b)=>a*b,1),tested=0;for(let L=P;L<P*P;L+=P){let S=reps(L);for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=j+1;k<S.length;k++){let B=[S[i],S[j],S[k]];tested++;let C=rect(B,ps);if(!C)continue;let A=makeA(ps,C).filter(a=>!B.some(b=>dist(a,b)===0)).sort((a,b)=>norm(a)-norm(b)).slice(0,3);if(A.length!==3||!A.some(a=>norm(a)===0))continue;let m=census(A,B,ps);if(m.sharp&&m.subperiod)return {ps,P,L,tested,A,B,...m}}}return {ps,P,tested,notFound:true}}

function run(){return [[5,13],[5,17],[5,29],[13,29],[13,101],[5,13,29]].map(find)}
console.log(JSON.stringify(run(),null,2));
