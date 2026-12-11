function replay(inputs){
const abs=x=>x<0n?-x:x,N=z=>z[0]**2n+z[1]**2n,plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],neg=x=>[-x[0],-x[1]],mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]],conj=x=>[x[0],-x[1]],scale=(x,k)=>x.map(a=>a*k),dot=(x,y)=>x[0]*y[0]+x[1]*y[1],det=(x,y)=>x[0]*y[1]-x[1]*y[0],B=x=>x.map(BigInt),key=x=>x.join(","),assert=(x,s)=>{if(!x)throw Error(s)},orbit=x=>[abs(x[0]),abs(x[1])].sort((a,b)=>a<b?-1:a>b?1:0).join(",");
function gcd(x,y){x=abs(x);y=abs(y);while(y){let r=x%y;x=y;y=r}return x}
function factor(p){for(let a=1;a<p;a++)for(let b=1;b<=a;b++)if(a*a+b*b===p)return [BigInt(a),BigInt(b)];throw Error("prime factor")}
let results=[],totals={cases:0,edges:0,axisPrimeChecks:0,quotientPrimeChecks:0,selectedWitnesses:0,pinnedNonorbitPairs:0,pinnedCrossAxisPairs:0,determinantFiberChecks:0,distinctCrossPinLabels:0};
for(let [name,rows] of inputs)for(let row of rows){if(!Array.isArray(row.selected)||!row.selected.length)continue;
let ps=row.seed.flat().concat(row.T),q=ps.map(BigInt),f=ps.map(factor),Q=q.reduce((a,b)=>a*b,1n),L=row.L,m=1<<q.length,n=m*L,R=row.seed.reduce((a,x)=>a*BigInt(x[0]),1n),S=row.seed.reduce((a,x)=>a*BigInt(x[1]),1n),cap2=Q**4n/BigInt(row.seed.length**2);
function product(h,mask){let z=[1n,0n];for(let i=0;i<f.length;i++)if(mask>>i&1)z=mul(z,h>>i&1?conj(f[i]):f[i]);return z}
let A=[],Ac=[],bb=[],U=[],all=m-1,shift=new Set(row.selected.map(x=>x.h));for(let h=0;h<m;h++){
let u=product(h,all);assert(key(u)===key(row.axes[h].U),"axis reconstruction");U.push(u);
let x=BigInt(row.axes[h].x);assert(x%2n===0n,"even scalar");for(let i=0;i<q.length;i++){let [a,b]=h>>i&1?conj(f[i]):f[i];assert((a-b*x)%q[i]===0n,"CRT axis");totals.axisPrimeChecks++}
for(let j=0;j<L;j++){let y=x+2n*Q*BigInt(j),yc=y;if(shift.has(h)){let y0=y+2n*Q*BigInt(L);yc=Q*(y0*y0+1n)<=cap2?y0:y-2n*Q*BigInt(L)}A.push(mul(u,[y,1n]));Ac.push(mul(u,[yc,1n]))}}
for(let pin of row.B){let z=B(pin.z),M0=pin.sc?S:R;for(let p of q){if(M0%p===0n)assert(z[0]%p===0n&&z[1]%p===0n,"rational support");else assert(N(z)%p!==0n,"unit outside");totals.quotientPrimeChecks++}bb.push(scale(z,Q))}
let nonorbit=0,crossaxis=0,acrossPins=0,detChecks=0;
function check(A,expected,deep){assert(new Set(A.concat(bb).map(key)).size===2*n,"disjoint");let K=new Map(),g=0n,rad=0n;for(let z of A.concat(bb))if(N(z)>rad)rad=N(z);assert(rad<=cap2,"physical cap");
for(let k=0;k<bb.length;k++){let z=B(row.B[k].z),M0=row.B[k].sc?S:R,local=new Map();
for(let i=0;i<A.length;i++){let d=plus(A[i],neg(bb[k])),raw=N(d);assert(raw%Q===0n,"normalization");let val=raw/Q;g=gcd(g,val);let entry=K.get(val)||{count:0,pins:new Set()};entry.count++;entry.pins.add(k);K.set(val,entry);let v=mul(d,conj(U[Math.floor(i/L)]));assert(v[0]%Q===0n&&v[1]%Q===0n,"integral residual");v=v.map(t=>t/Q);assert(N(v)===val,"residual norm");let list=local.get(val)||[];list.push([i,v]);local.set(val,list)}
if(deep){for(let list of local.values())for(let i=0;i<list.length;i++)for(let j=i+1;j<list.length;j++){let [ii,w]=list[i],[jj,v]=list[j],h=Math.floor(ii/L),g=Math.floor(jj/L);if(orbit(w)!==orbit(v))nonorbit++;if(h===g)continue;crossaxis++;let dm=h^g,C=product(h,all^dm),D=product(h,dm),E=N(D),M=N(C),alpha=dot(C,z),beta=det(C,z);assert(E*M===Q&&alpha%E===0n&&alpha%M0===0n,"projection divisibility");let [a,b]=D,x=BigInt(row.axes[h].x)+2n*Q*BigInt(ii%L),y=BigInt(row.axes[g].x)+2n*Q*BigInt(jj%L);assert((x-y-2n*b*beta)*(x+y-2n*a*alpha)===-4n*b*alpha*(1n-a*beta),"factorization");
if(orbit(w)!==orbit(v)){let lcm=E*M0/gcd(E,M0);assert(alpha!==0n&&N(z)*M>=lcm*lcm,"nonorbit radius cost")}}
for(let dm=1;dm<=all;dm++){let E=N(product(0,dm)),M=Q/E,Eg=E/gcd(E,M0);if(Eg<=M)continue;let eligible=new Map();for(let h=0;h<m;h++){let C=product(h,all^dm);if(dot(C,z)%E===0n)eligible.set(key(C),C)}let cs=[...eligible.values()];for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++)assert(det(cs[i],cs[j])===0n,"determinant concentration");assert(cs.length<=1,"unique matching orientation");detChecks++}
}}
let histogram={};for(let x of K.values()){histogram[x.count]=(histogram[x.count]||0)+1;if(deep&&x.pins.size>1)acrossPins++}
assert(g===1n&&K.size===expected.K&&String(rad)===expected.radiusSquared&&JSON.stringify(histogram)===JSON.stringify(expected.hist),"complete palette replay");totals.edges+=n*n;
}
check(A,row.constructed,true);check(Ac,row.control,false);
for(let k=0;k<row.selected.length;k++){let s=row.selected[k],h=s.h,g=s.g,z=B(s.z),C=product(h,all^(h^g)),D=product(h,h^g),M=N(C),E=N(D),alpha=dot(C,z),beta=det(C,z),[a,b]=D,x=BigInt(s.x),y=BigInt(s.y),w=B(s.rh),v=B(s.rg);assert(key(C)===key(s.C)&&key(D)===key(s.D),"factor masks");assert(N(w)===N(v)&&orbit(w)!==orbit(v),"nonassociate witness");assert(N(plus(A[h*L],neg(bb[k])))===N(plus(A[g*L],neg(bb[k]))),"raw mixed witness");let d=x-y-2n*b*beta,e=x+y-2n*a*alpha;assert(d%(2n*M)===0n&&e%(2n*E)===0n&&alpha%(M*E)===0n,"scaled divisor integers");assert((d/(2n*M))*(e/(2n*E))===-b*(alpha/(M*E))*(1n-a*beta),"scaled divisor equality");totals.selectedWitnesses++}
totals.cases++;totals.pinnedNonorbitPairs+=nonorbit;totals.pinnedCrossAxisPairs+=crossaxis;totals.determinantFiberChecks+=detChecks;totals.distinctCrossPinLabels+=acrossPins;
results.push({name,T:row.T,n,K:row.constructed.K,control:row.control.K,nonorbit,crossaxis,acrossPins,detChecks,selected:row.selected.length,sameRadius:row.constructed.radiusSquared===row.control.radiusSquared});
}
return {totals,results};
}
const fs=require("fs"),path=require("path");
console.log(JSON.stringify(replay(["nonassociate-search","divisor-search"].map(n=>[n,JSON.parse(fs.readFileSync(path.join(__dirname,n+".json"),"utf8"))])),null,2));
