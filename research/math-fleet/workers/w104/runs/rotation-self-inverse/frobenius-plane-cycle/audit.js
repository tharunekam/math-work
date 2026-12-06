function audit(){
const gcd=(a,b)=>b?gcd(b,a%b):a;
function field(n){let Q=1<<n,M=Q-1;for(let p=Q+1;p<2*Q;p+=2){let E=[],L=new Int32Array(Q).fill(-1),x=1;while(x&&L[x]<0){L[x]=E.length;E.push(x);x<<=1;if(x&Q)x^=p}if(E.length===M&&x===1)return {p,E,L,Q,M}}throw Error('field')}
const assert=(b,s)=>{if(!b)throw Error(s)};
let rows=[],examples={};
for(let n=2;n<=12;n++){
let {p,E,L,Q,M}=field(n),row={n,p,units:0,good:0,four:0,scalar_plane_orbits:0,identity:0,transposition:0,three_cycle:0,transposition_degree4:0,transposition_degree2:0,three_cycle_trace_checks:0,independent_trace_and_plane_checks:0};
const div=(x,y)=>x?E[(L[x]-L[y]+M)%M]:0, pw=(x,d)=>x?E[L[x]*d%M]:0, frob=(x,k)=>pw(x,2**k), key=xs=>[...xs].sort((a,b)=>a-b).join(',');
const deg=x=>{for(let k=1;k<=n;k++)if(frob(x,k)===x)return k};
function mul(x,y){let z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&Q)x^=p}return z}
function pow(x,k){let z=1;while(k){if(k&1)z=mul(z,x);x=mul(x,x);k>>=1}return z}
const fr=(x,k)=>pow(x,2**k);
for(let d=1;d<M;d++){if(gcd(d,M)!==1)continue;row.units++;
let f=Array.from({length:Q},(_,x)=>pw(x,d)), bins=new Map();
for(let x=0;x<Q;x+=2){let b=f[x]^f[x^1];if(!bins.has(b))bins.set(b,[]);bins.get(b).push(x)}
if([...bins.values()].some(xs=>xs.length>2))continue;row.good++;
let triples=new Map(),actual=new Array(n+1).fill(0),expected=new Array(n+1).fill(0);
for(let [b,xs] of bins){if(xs.length!==2)continue;row.four++;actual[deg(b)]++;
let [x,y]=xs,r=x^y, P=[x,x^1,y,y^1], B=[1,r,r^1].map(a=>div(f[x]^f[x^a],f[a])),k=key(new Set(B));
if(new Set(B).size===1){assert(n%2===0&&b===1,'singleton');continue}
assert(new Set(B).size===3,'triple');assert(B.every(z=>bins.get(z)?.length===2),'closure');
if(!triples.has(k))triples.set(k,{B,P,x,r,b});
}
if(n%2===0)expected[1]++;
let seen=new Set();
for(let [k,o] of triples){if(seen.has(k))continue;
let ell=0,B=o.B;do{seen.add(key(B));B=B.map(z=>frob(z,1));ell++;assert(ell<=n,'orbit')}while(key(B)!==k);
assert(n%ell===0,'length');row.scalar_plane_orbits++;
let fixed=o.B.filter(z=>frob(z,ell)===z);
if(fixed.length===3){row.identity++;expected[ell]+=3*ell;assert(o.B.every(z=>deg(z)===ell),'identity degree');}
else if(fixed.length===1){row.transposition++;expected[ell]+=ell;expected[2*ell]+=2*ell;assert(n%(2*ell)===0&&deg(fixed[0])===ell,'transposition degree');
let [x,y]=bins.get(fixed[0]),r=x^y,t=frob(x,ell)^x;assert(frob(r,ell)===(r^1),'r conjugate');assert([0,1,r,r^1].includes(t),'affine shift');
if(t===0||t===1){row.transposition_degree2++;assert(frob(x,2*ell)===x,'quadratic');}
else {row.transposition_degree4++;assert(frob(x,2*ell)===(x^1)&&frob(x,4*ell)===x&&n%(4*ell)===0,'quartic');if(!examples.quartic)examples.quartic={n,p,d,ell,b:fixed[0],x,r,t};}
assert(fr(r,ell)===(r^1)&&fr(x,ell)===(x^t),'independent transposition');for(let z of [x,x^1,y,y^1])assert((pow(z,d)^pow(z^1,d))===fixed[0],'independent derivative');row.independent_trace_and_plane_checks++;
}
else {assert(fixed.length===0&&n%(3*ell)===0,'cycle');row.three_cycle++;expected[3*ell]+=3*ell;assert(o.B.every(z=>deg(z)===3*ell),'3-cycle degree');
let a=[1,o.r,o.r^1].find(a=>div(f[o.x]^f[o.x^a],f[a])===frob(o.b,ell));assert(a!==undefined,'scale');
assert(key(o.P.map(z=>frob(z,ell)))===key(o.P.map(z=>div(z,a))),'scaled plane');
let s=E.find(z=>pw(z,2**ell-1)===a);assert(s!==undefined,'Hilbert90');let P=o.P.map(z=>z?E[(L[z]+L[s])%M]:0);
assert(key(P.map(z=>frob(z,ell)))===key(P),'stable plane');let centers=P.filter(z=>frob(z,ell)===z);assert(centers.length===1,'center');let c=centers[0],v=P.find(z=>z!==c)^c;
assert((v^frob(v,ell)^frob(v,2*ell))===0,'trace zero');assert(P.every(z=>frob(z,3*ell)===z),'cubic');
assert((f[c^v]^frob(f[c^v],ell)^frob(f[c^v],2*ell))===f[c],'trace value');row.three_cycle_trace_checks++;
assert(fr(c,ell)===c&&(v^fr(v,ell)^fr(v,2*ell))===0,'independent trace');let val=pow(c^v,d);assert((val^fr(val,ell)^fr(val,2*ell))===pow(c,d),'independent trace value');row.independent_trace_and_plane_checks++;if(!examples.cubic)examples.cubic={n,p,d,ell,b:o.b,c,v,P};
}
}
assert(actual.every((x,j)=>x===expected[j]),'degree histogram');
for(let j=1;j<=n;j++)if(n%2&&j%3)assert(actual[j]%(3*j)===0,'odd degree congruence');
}
rows.push(row);
}
return {rows,totals:Object.fromEntries(Object.keys(rows[0]).filter(k=>!['n','p'].includes(k)).map(k=>[k,rows.reduce((s,r)=>s+r[k],0)])),examples};
}
console.log(JSON.stringify(audit(),null,2));
