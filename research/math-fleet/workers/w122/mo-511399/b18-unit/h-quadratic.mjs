function hQuadraticOverlap(){
const S=1n<<384n,M=10n**22n,ceil=(a,b)=>(a+b-1n)/b,exact=n=>[n*S,n*S];function isqrt(n){if(n<2n)return n;let z=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const w=(z+n/z)>>1n;if(w>=z)return z;z=w;}}
const root=n=>{const u=isqrt(n*S*S);return[u,u+1n]},add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]],prod=(a,b)=>{if(a[0]<0n||b[0]<0n)throw Error('signed product');return[a[0]*b[0]/S,ceil(a[1]*b[1],S)]},div=(a,b)=>{if(a[0]<0n||b[0]<=0n)throw Error('signed division');return[a[0]*S/b[1],ceil(a[1]*S,b[0])]},scale=(k,a)=>[k*a[0],k*a[1]];
function atanh(v){if(v[1]>ceil(S,3n)+2n)throw Error('series radius');let t=v,ans=[0n,0n];const v2=prod(v,v);for(let j=0n;j<200n;j++){const d=2n*j+1n;ans=add(ans,[t[0]/d,ceil(t[1],d)]);t=prod(t,v2);}const result=scale(2n,ans);result[1]+=2n;return result;}
const log2=atanh([S/3n,ceil(S,3n)]);function log(x){let k=0n;while(x[0]>=2n*S){x=[x[0]/2n,ceil(x[1],2n)];k++;}if(x[0]<S||x[1]>2n*S)throw Error('normalization');return add(scale(k,log2),atanh(div(sub(x,exact(1n)),add(x,exact(1n)))));}
const A=add(exact(215n),scale(12n,root(321n))),B=add(exact(3n),scale(2n,root(2n))),H=add(exact(18n),root(321n)),den=log(B),tau=div(log(A),den);
const qs=[];let n=tau[0],d=S,p0=0n,p1=1n,q0=1n,q1=0n;while(d&&q1<10n**33n){const a=n/d;[p0,p1]=[p1,a*p1+p0];[q0,q1]=[q1,a*q1+q0];[n,d]=[d,n%d];if(q1>6n*M)qs.push([p1,q1]);}
function abs(t){return t<0n?-t:t}const models=[];for(const [u,v] of [[13n,2n],[17n,8n]]){
 const G=add(exact(u),scale(v,root(2n))),gamma=div(prod(scale(2n,root(2n)),H),G),mu=div(log(gamma),den);let cert=null;
 for(const [p,q] of qs){const error=[p*S-q*tau[1],p*S-q*tau[0]],err=abs(error[0])>abs(error[1])?abs(error[0]):abs(error[1]);const a=q*mu[0],b=q*mu[1],i=(a+b+S)/(2n*S);const lo=a-i*S,hi=b-i*S;if(lo*hi<=0n||abs(lo)>S/2n||abs(hi)>S/2n)continue;const distance=abs(lo)<abs(hi)?abs(lo):abs(hi),gap=distance-M*err;if(gap<=S/16n)continue;let cap=0;while(5n**BigInt(cap)<16n*q)cap++;cert={p:String(p),q:String(q),nearest:String(i),lowerGapNumerator:String(gap),scale:String(S),mUpper:cap};break;}
 if(!cert)throw Error('no reduction');
 const hvals=new Map;let t=18n,z=1n;for(let j=0;j<=cert.mUpper;j++){if(t%18n===0n)hvals.set(String(t/18n),j);[t,z]=[215n*t+3852n*z,12n*t+215n*z];}
 let y=u,w=v;const matches=[];for(let j=0;j<=cert.mUpper;j++){if((w+4n)%36n===0n){const q=(w+4n)/36n;if(hvals.has(String(q))&&(q-1n)%40n===0n)matches.push({n:hvals.get(String(q)),m:j,b:String((q-1n)/40n)});}[y,w]=[3n*y+4n*w,2n*y+3n*w];}models.push({seed:[String(u),String(v)],certificate:cert,matches});}
return {heightLimit:String(M),models};}
console.log(JSON.stringify(hQuadraticOverlap(),null,2));
