function search(){
const P=[[5,2,1],[13,3,2],[17,4,1],[101,10,1],[109,10,3],[113,8,7]],q=P.reduce((a,p)=>a*p[0],1),M=64;
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],N=a=>a[0]*a[0]+a[1]*a[1],key=a=>a.join(","),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)},mod=(x,m)=>(x%m+m)%m;
const words=[];for(let w=0;w<64;w++){let x=0,y=0;for(let i=0;i<6;i++)if(i<3)x^=(w>>i)&1;else y^=(w>>i)&1;if(!x&&!y)words.push(w)}
const gen=(w,F)=>P.reduce((a,p,i)=>mul(a,F.includes(i)?[p[0],0]:[p[1],(w>>i&1)?-p[2]:p[2]]),[1,0]);
function full(w,c,mode){if(mode==="primitive")return [];let j=words.indexOf(w);return [mod(j+c,3),3+mod(Math.floor(j/3)+c,3)]}
function block(w,c,h,mode,center){let F=full(w,c,mode),g=gen(w,F),gN=N(g),u=mul(center,[g[0],-g[1]]).map(x=>Math.round(x/gN)),r=4,pts=[];
while(pts.length<h){pts=[];for(let x=u[0]-r;x<=u[0]+r;x++)for(let y=u[1]-r;y<=u[1]+r;y++){if(mod(x+y,2)!==c||gcd(x*x+y*y,q)!==1)continue;let z=mul(g,[x,y]),d=N([z[0]-center[0],z[1]-center[1]]);if(!Number.isSafeInteger(d)||!Number.isSafeInteger(N(z)))throw Error("range");pts.push({z,d,w,F})}pts.sort((a,b)=>a.d-b.d||N(a.z)-N(b.z)||a.z[0]-b.z[0]||a.z[1]-b.z[1]);r*=2;if(r>256)throw Error("quota")}
return pts.slice(0,h)}
const dist=(a,b)=>{let k=N([a.z[0]-b.z[0],a.z[1]-b.z[1]]);if(!Number.isSafeInteger(k)||k<=0)throw Error("bad distance");return k};
function flatten(G){return G.flat()}
function evaluate(G){let A=flatten(G[0]),B=flatten(G[1]);if(new Set(A.concat(B).map(x=>key(x.z))).size!==A.length+B.length)return null;let K=new Map(),g=0;for(let a of A)for(let b of B){let k=dist(a,b);K.set(k,(K.get(k)||0)+1);g=gcd(g,k)}return {K,g}}
function run(n,mode){
let h=n/16, G=[0,1].map(c=>words.map(w=>block(w,c,h,mode,[0,0])));
let init=evaluate(G);if(!init)throw Error("initial duplicate");
let baseline=init.K.size,initialT=Math.max(...flatten(G[0]).concat(flatten(G[1])).map(a=>N(a.z)/q)),step=Math.max(1,Math.round(Math.sqrt(q*initialT)/3));
let centers=[[0,0],[step,0],[-step,0],[0,step],[0,-step],[step,step],[-step,-step],[step,-step],[-step,step]], best=init.K.size, attempts=0, accepted=0,dups=0,trace=[best];
for(let round=0;round<2;round++){for(let j=0;j<16;j++){let ix=(j*5+round*3)%16,old=[G[0][ix],G[1][ix]],bestPair=old,bestLocal=best;for(let i=0;i<centers.length;i++){let c=centers[i],d=round===0?c:[-c[0],-c[1]];G[0][ix]=block(words[ix],0,h,mode,c);G[1][ix]=block(words[ix],1,h,mode,d);let v=evaluate(G);attempts++;if(!v){dups++;continue}if(v.g===1&&v.K.size<bestLocal){bestLocal=v.K.size;bestPair=[G[0][ix],G[1][ix]]}}
G[0][ix]=bestPair[0];G[1][ix]=bestPair[1];if(bestLocal<best){best=bestLocal;accepted++;trace.push(best)}
}}
let A=flatten(G[0]),B=flatten(G[1]),K=evaluate(G),T=Math.max(...A.concat(B).map(a=>N(a.z)/q)),E=new Map(),D=new Map(),labels=new Map(),minPin=n,maxPinFiber=0,maxType=0;
for(let C of [A,B]){let types=new Map();for(let a of C){if(N(a.z)%q)throw Error("norm");let t=P.map((p,i)=>a.z.every(x=>x%p[0]===0)?2:(a.w>>i&1)).join("");types.set(t,(types.get(t)||0)+1);for(let i=0;i<6;i++)if((t[i]==="2")!==a.F.includes(i))throw Error("full slot")}maxType=Math.max(maxType,...types.values())}
for(let a of A){let pin=new Map();for(let b of B){let d=[a.z[0]-b.z[0],a.z[1]-b.z[1]],k=dist(a,b),e=q/gcd(q,k);if(!P.slice(0,3).some(p=>k%p[0]===0)||!P.slice(3).some(p=>k%p[0]===0))throw Error("coverage");E.set(e,(E.get(e)||0)+1);pin.set(k,(pin.get(k)||0)+1);let dk=key(d);D.set(dk,(D.get(dk)||0)+1);labels.set(k,(labels.get(k)||0)+1)}
minPin=Math.min(minPin,pin.size);for(let f of pin.values())maxPinFiber=Math.max(maxPinFiber,f)}
function r2(h){let m=h,v=4;for(let p=2;p*p<=m;p+=(p===2?1:2)){if(m%p)continue;let k=0;while(m%p===0){m/=p;k++}if(p%4===3&&k%2)return 0;if(p%4===1)v*=k+1}if(m%4===3)return 0;if(m%4===1&&m>1)v*=2;return v}
function leCap(c,a,e,T){let C=BigInt(c),U=BigInt(a),E=BigInt(e),R=BigInt(T),x=C*E-U*(E+4n*R);return x<=0n||x*x<=16n*U*U*R*E}
let eLo=0,maxVector=0,maxLabel=0,checks=0,vectorChecks=0;
for(let [k,c] of labels){let e=q/gcd(q,k),h=k/(q/e),a=M*r2(h);if(!Number.isInteger(h)||!a||!leCap(c,a,e,T))throw Error("label capacity");checks++;maxLabel=Math.max(maxLabel,c);if(e<=T)eLo+=c}
for(let [s,c] of D){let d=s.split(",").map(Number),k=N(d),e=q/gcd(q,k),f=gcd(q,gcd(...d)),a=2**P.filter(p=>(e*f)%p[0]===0).length;if(!leCap(c,a,e,T))throw Error("vector capacity");maxVector=Math.max(maxVector,c);vectorChecks++}
return {n,mode,baseline,K:K.K.size,gcd:K.g,T,initialT,attempts,accepted,dups,trace,maxType,minPin,maxPinFiber,eLo,classes:E.size,maxVector,maxLabel,checks,vectorChecks,A:A.map(x=>x.z),B:B.map(x=>x.z)}
}
let results=[];for(let n of [96,192])for(let mode of ["primitive","double"])results.push(run(n,mode));return {q,primes:P,results};
}
console.log(JSON.stringify(search(),null,2));
