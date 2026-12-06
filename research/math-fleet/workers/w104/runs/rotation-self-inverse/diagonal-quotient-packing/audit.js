// Independent quotient reconstruction
function audit(){
const assert=(c,msg)=>{if(!c)throw Error(msg||'assertion')};
function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
function field(n){let Q=2**n,M=Q-1;for(let p=Q+1;p<2*Q;p+=2){let E=new Uint32Array(M),L=new Int32Array(Q);L.fill(-1);let x=1,i=0;while(i<M&&L[x]<0){E[i]=x;L[x]=i++;x<<=1;if(x&Q)x^=p}if(i===M&&x===1)return {Q,M,E,L,p}}throw Error('no primitive model')}
function run(n){
 const {Q,M,E,L,p}=field(n),mod=x=>(x%M+M)%M;
 const mul=(a,b)=>a&&b?E[(L[a]+L[b])%M]:0;
 const div=(a,b)=>a?E[mod(L[a]-L[b])]:0;
 let summary={early_excluded:0,complete_histograms:0,direct_inputs:0,fixed_swap_excluded:0,cross_only_excluded:0,diagonal_survivors:0};
 for(let d=1;d<M;d++){if(d*d%M!==1)continue;let A=gcd(d-1,M),B=gcd(d+1,M);assert(A*B===M);
 if(A*(A+1)/2>2*M){summary.early_excluded++;continue}
 const y=r=>E[mod(L[r]*(1-d))], F=new Map(),K=new Map(),C=new Map();
 const add=(map,key)=>map.set(key,(map.get(key)||0)+1);
 add(F,1);
 for(let i=1;i<=(A-1)/2;i++){let t=E[B*i];add(F,y(1^t))}
 let early=false;
 for(let i=1;i<=(B-1)/2;i++){let h=E[A*i],hi=E[M-A*i],r=h^hi,z=div(h,r),b=y(r);let v=K.get(b)||[];v.push(z);K.set(b,v);if(v.length>2){early=true;break}}
 if(early){summary.early_excluded++;continue}
 for(const [b,v] of K){if(v.length===2){let u=v[0]^v[1];assert(u!==0&&u!==1);add(C,mul(b,y(u)));add(C,mul(b,y(u^1)))}}
 let direct=new Uint32Array(Q);let f=x=>x?E[L[x]*d%M]:0;for(let x=0;x<Q;x++)direct[f(x)^f(x^1)]++;
 let bbad=false,cbad=false,sumF=0,sumK=0,sumC=0,D=0,E2=0;
 for(let i=0;i<B;i++){let b=E[A*i],a=F.get(b)||0,k=(K.get(b)||[]).length,c=C.get(b)||0;sumF+=a;sumK+=k;sumC+=c;if(k===2)D++;if(a+k===2)E2++;assert(direct[b]===2*(a+k+2*c),[n,d,b,a,k,c,direct[b]].join(' '));if(a+k>2)bbad=true;if(a+k+2*c>2)cbad=true}
 assert(sumF===(A+1)/2&&sumK===(B-1)/2&&sumC===2*D);if(!cbad){assert((A+B)/2-E2+2*D<=B);assert((A+B)/2+4*D<=2*B)}
 summary.complete_histograms++;summary.direct_inputs+=Q;
 if(bbad)summary.fixed_swap_excluded++;else if(cbad)summary.cross_only_excluded++;else summary.diagonal_survivors++;
 }
 return {n,p,summary};
}
return Array.from({length:15},(_,i)=>run(i+2))}
console.log(JSON.stringify(audit(),null,2));
