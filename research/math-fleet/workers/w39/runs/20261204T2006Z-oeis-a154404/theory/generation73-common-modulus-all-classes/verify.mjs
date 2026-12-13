function main(){
const fail=m=>{throw Error(m)},ok=(b,m)=>{if(!b)fail(m)},mod=(a,q)=>Number((a%BigInt(q)+BigInt(q))%BigInt(q));
const qs=[2161,2521,3571,4969,5779,6709,9901,10711,13451],tail=[101,103,107],wp=[3,5,7,11,13,17,19],D=wp.reduce((v,p)=>v*BigInt(p-2),1n);
const prime=q=>{if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true};
const periods=qs.map(q=>{ok(prime(q),"prime");let a=0,b=1,P=0;do{[a,b]=[b,(a+b)%q];P++;ok(P<=q*q,"period")}while(a!==0||b!==1);ok((q-1)%P===0,"split period");return {q,P,J:(q-1)/P}});
const Y=128,F=[0n,1n];while(F.length<=Y)F.push(F.at(-1)+F.at(-2));
const C=[1n,1n];while(C.length<=4){let t=BigInt(C.length-1);C.push(C.at(-1)*(4n*t+2n)/(t+2n))}
const result={Y,periods,weight_primes:wp,tail,scenarios:0,classes:0,colliding_classes:0,guarded_steps:0,guard_failures:0,steps_below_threshold:0,threshold_reached:0,tail_assignments:0,tail_weight_checks:0,crt_checks:0,rows:[]};
const sum=a=>a.reduce((s,v)=>s+v.w,0n),weight=d=>{ok(d!==0n,"zero difference");let w=D;for(const p of wp)if(d%BigInt(p)===0n)w=w/BigInt(p-2)*BigInt(p-1);return w};
const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a};
const crt=(a,M,b,q)=>{let k=0n;while(mod(a+M*k,q)!==b)k++;return a+M*k};
const R=tail.reduce((a,q)=>a*BigInt(q),1n),phiR=tail.reduce((a,q)=>a*BigInt(q-1),1n);
for(let T=1;T<=4;T++){
const inventory=[];for(let s=2;s<=Y;s++)for(let t=1;t<=T;t++)inventory.push({s,t,z:F[s]+C[t]});
const hs=[...new Set(inventory.map(v=>v.z))].filter(h=>h<=F[Y-3]);ok(phiR>BigInt(3*hs.length),"tail capacity");
for(const en of [1,2,3,4]){
let row={T,eta:en,classes:hs.length,guarded:0,failed:0,crossed:0,tail_assignments:0};
const used=new Set();const eta=BigInt(en);
for(const h of hs){
result.classes++;const E=inventory.filter(v=>v.z===h);if(E.length>1)result.colliding_classes++;
const full=inventory.filter(v=>v.z!==h).map(v=>({...v,w:weight(h-v.z)}));let live=full,a=0n,M=1n,phi=1n;
let crossed=false,good=true;
const qmin=BigInt(qs[0]);
for(const {q,P,J} of periods){
ok(J>2*T,"index");const before=sum(live),oldM=M,oldphi=phi;const below=M*before<eta*phi*BigInt(Y)*D;const prot=mod(h,q);let b=prot===0?1:0;
if(!below){
const mass=new Map();for(const v of live){const x=mod(v.z,q);mass.set(x,(mass.get(x)||0n)+v.w)}ok(mass.size<=T*P,"support");
if(4n*(mass.get(prot)||0n)>before){result.guard_failures++;row.failed++;good=false;break}
let best=-1n;for(const [x,w] of mass)if(x!==prot&&w>best){b=x;best=w}
ok(best>=0n&&4n*BigInt(T*(q-1))*best>=3n*BigInt(J)*before,"selected mass");
result.guarded_steps++;row.guarded++;
}else{crossed=true;result.steps_below_threshold++}
a=crt(a,M,b,q);M*=BigInt(q);phi*=BigInt(q-1);
ok(gcd(a-h,M)===1n,"protected");
live=live.filter(v=>mod(v.z,q)!==b);
const exact=full.filter(v=>gcd(a-v.z,M)===1n);ok(exact.length===live.length&&sum(exact)===sum(live),"refilter");result.crt_checks+=full.length;
if(!below)ok(M*sum(live)*oldphi*4n*BigInt(T*(q-1))<=oldM*before*phi*BigInt(4*T*(q-1)-J),"contraction");
else ok(M*sum(live)*oldphi<=oldM*before*phi*BigInt(q)/(BigInt(q-1))||M*sum(live)*BigInt(q-1)*oldphi<=oldM*before*phi*BigInt(q),"arbitrary extension");
if(crossed)ok(M*sum(live)*(qmin-1n)<=eta*phi*BigInt(Y)*D*qmin,"threshold invariant")
}
if(!good)continue;
if(M*sum(live)<eta*phi*BigInt(Y)*D)crossed=true;
if(crossed){result.threshold_reached++;row.crossed++}
for(let k=0;k<3;k++){
let code=0n;while(used.has(code.toString())||gcd(code-h,R)!==1n)code++;
ok(code<R,"greedy allocation");used.add(code.toString());let aa=a,MM=M;for(const q of tail){aa=crt(aa,MM,mod(code,q),q);MM*=BigInt(q)}
ok(aa%M===a&&aa%R===code&&gcd(aa-h,MM)===1n,"tail CRT");
let live2=full.filter(v=>gcd(aa-v.z,MM)===1n);ok(sum(live2)<=sum(live),"tail nonincrease unnormalized");
result.tail_assignments++;row.tail_assignments++;result.tail_weight_checks+=full.length;
}
}
result.scenarios++;result.rows.push(row);
}
}
return result
}
const result=main();console.log(JSON.stringify(result));
