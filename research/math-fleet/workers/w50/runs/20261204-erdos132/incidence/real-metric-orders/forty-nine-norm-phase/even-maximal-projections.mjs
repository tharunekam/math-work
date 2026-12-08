function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function fourProjection(n){const F=field7(),V=[...Array(49).keys()],hs=[1,2,3,4,5,6],g=[1,3].map(h=>V.filter(u=>F.norm(u)===h)),C=hs.map(h=>V.find(u=>F.norm(u)===h)),mg=Math.ceil(n/7),shift=2*mg*n-7*mg**2,rem=n-7*mg,T=n*n+7*n-8*shift,min=n%7*Math.ceil(n/7)**2+(7-n%7)*Math.floor(n/7)**2-shift,max=T-4*min;
const key=(u,v,w)=>u*1048576+(v+256)*1024+w+256;
const cc=new Map;function rec(a,b){if(a.length<6){for(let k=Math.max(0,b-7*(6-a.length));k<=Math.min(7,b);k++)rec(a.concat(k),b-k);return}if(b<0||b>7)return;a=a.concat(b).map(k=>k-mg);const q=[0,1,2].map(j=>a.reduce((s,x,i)=>s+x*a[(i+j)%7],0));if(q[0]<=max-3*min)cc.set(key(...q),q)}rec([],n);
const A=[...cc.values()].sort((a,b)=>a[0]-b[0]);const two=new Set,by=new Map;for(const [i,b,c]of A)for(const [j,d,e]of A){const z=i+j;if(z>max-2*min)break;let K=key(z,b+d,c+e);if(!two.has(K)){two.add(K);if(!by.has(z))by.set(z,[]);by.get(z).push([b+d,c+e])}}
const coefficients=g.map(H=>[0,1,2].map(j=>C.map(d=>H.filter(u=>F.dot(u,d)===j).length)));
const mem=new Map;function has(t){const [z,a,b]=t,k=key(...t);if(mem.has(k))return mem.get(k);for(const [m,arr]of by){if(m>z/2||!by.has(z-m))continue;for(const [x,y]of arr)if(Math.abs(a-x)<=z-m&&Math.abs(b-y)<=z-m&&two.has(key(z-m,a-x,b-y))){mem.set(k,true);return true}}mem.set(k,false);return false}
function check(E){const queries=coefficients.map(H=>H.map((c,j)=>(j===0?4*n:0)-4*shift+c.reduce((s,x,i)=>s+x*E[i+1],0)));return {queries,ok:queries.every(has)}}
return {check,n,one:A.length,numPair:two.size,shift,min,max,T}}
function maximal(N){const n=Math.min(N,49-N),C=fourProjection(n),norms=[1,2,3,4,5,6],rows=[],survivors=[],seen=new Set();let nraw=0;
function process(b){if(b.slice(1).reduce((s,x)=>s+x,0)!==N/2-1||b.filter(x=>x===1).length>=4)return;
 const keys=norms.map(u=>norms.map(h=>b[h*u%7]).join(''));const key=keys.slice().sort()[0];if(seen.has(key))return;seen.add(key);
 for(const d of norms){const E=[0,...norms.map(h=>(N+1)*b[h]+(h===d?1:0))];const small=[0,...norms.map(h=>N===n?E[h]:E[h]+196-8*N)];let x=small.some(t=>t<0)?{ok:false,queries:null}:C.check(small);let q={b:b.slice(),d,E,complement:n!==N,...x};rows.push(q);if(x.ok)survivors.push(q)}}
function go(b){if(b.length===7){process(b);return}for(let j=1;j<=3;j++)go(b.concat(j))}go([0]);return {N,screened:rows.length,cases:rows,survivors,rowProfiles:C.one,twoRowProfiles:C.numPair}}
const rows=[];for(let N of [38,36,34,32,30,28,26,24,22,20])rows.push(maximal(N));for(const a of rows){const b=a.N===38?3:a.N===26?2:0;if(a.survivors.length!==(b?6:0)||a.survivors.some(x=>x.b.slice(1).some(k=>k!==b)))throw Error('profile')}console.log(JSON.stringify(rows,null,2));
