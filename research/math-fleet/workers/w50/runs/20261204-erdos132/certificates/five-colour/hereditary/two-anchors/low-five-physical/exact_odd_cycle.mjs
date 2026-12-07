function checkOdd(){
const out={};const independent={};
for(const n of [3,5,7,9]){let labelled=0,admitted=0;const opt=9-n,total=(n+1)**opt,choice=[];for(let m=0;m<512;m++){const a=Array.from({length:9},(_,i)=>i).filter(i=>m&(1<<i));if(a.length===5)choice.push(a);}
for(let mask=0;mask<total;mask++){let x=mask;const parent=[];for(let i=0;i<opt;i++){parent.push(x%(n+1));x=Math.floor(x/(n+1));}const E=(a,b)=>{if(a>b)return E(b,a);if(b<n)return b===a+1||(a===0&&b===n-1);return a<n&&parent[b-n]===a;};
const trial=choice.find(s=>s.every((a,i)=>s.slice(i+1).every(b=>!E(a,b))));labelled++;if(!trial)admitted++;}
independent[n]={attachments:labelled,withoutIndependentFive:admitted};}
out.diameterCycles=independent;
let desc=0,quints=0;
const sh=(i,j)=>(i+j)%9;for(let x=0;x<9;x++)for(let y=0;y<9;y++){if(y===x||y===sh(x,2)||y===sh(x,7))continue;let good=false;for(let c=0;c<9;c++)for(let k=2;k<=7;k++){const earlier=sh(c,k%2?1:8),later=sh(c,k%2?8:1);if(x===sh(c,k)&&earlier!==x&&later===y)good=true;}if(!good)throw Error("no shorter edge");desc++;}
for(let i=0;i<9;i++){const s=[0,1,2,5,6].map(t=>sh(i,t));const es=[];for(const a of s)for(const b of s)if(b===sh(a,2))es.push([a,b]);if(es.length!==1||es[0][0]!==i||es[0][1]!==sh(i,2))throw Error("incorrect gap-two quintet");quints++;}
out.shortest={strictDescentForEveryOtherDirectedEdge:desc,uniqueFiveSetEdgeWitnesses:quints};
const V=[];for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)V.push([x,y]);const add=(u,v)=>[u[0]+v[0],u[1]+v[1]],sub=(u,v)=>[u[0]-v[0],u[1]-v[1]],n=u=>u[0]**2+u[1]**2,det=(u,v)=>u[0]*v[1]-u[1]*v[0];
let exact=0,nonzero=0,tri=0;
for(const u of V)for(const v of V)if(n(u)===n(v))for(const w of V){
const L=n(add(u,v))*(n(sub(w,u))-n(sub(w,v))),R=4*det(u,v)*(det(u,w)+det(v,w));if(L!==R)throw Error("invalid bisector identity");exact++;if(R)nonzero++;
const r=n(u),s=n(add(u,v));if(s>0&&n(w)===r&&n(add(v,w))===s&&n(add(add(u,v),w))<=r){
for(let i=0;i<2;i++)if(r*(u[i]+w[i])!==(s-2*r)*v[i])throw Error("recurrence failed");tri++;}}
out.bisector={exactIntegerTrials:exact,strictComparisons:nonzero,integerDiameterTriples:tri};
const nrm=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],scale=(k,u)=>[k*u[0],k*u[1]];let four=0;
for(let p=1n;p<12n;p++)for(let q=p+1n;q<28n;q++){const den=p*p+q*q,rot=[p*p-q*q,2n*p*q],u=scale(den**3n,[1n,0n]),v=scale(den**2n,rot),w=scale(den,mul(rot,rot)),x=mul(mul(rot,rot),rot),R=nrm(u),S=nrm(add(u,v)),t=nrm(add(add(u,v),w)),f=nrm(add(add(add(u,v),w),x));if(t>R)continue;
if(R**2n*t!==(S-R)**2n*R || R**2n*f!==(S-2n*R)**2n*S)throw Error("four-chord identity failed");four++;
}out.rationalRotationQuadruples=four;return out;
}
console.log(JSON.stringify(checkOdd(),null,2));
