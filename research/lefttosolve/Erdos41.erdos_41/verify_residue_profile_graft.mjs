function verifyProfileGraft(){
let seed=2481205, cases=0, deleted=0, retained=0, trials=0, nonzero=0, shortChecks=0;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
const b3=a=>{const s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let z=a[i]+a[j]+a[k];if(s.has(z))return false;s.add(z);}return true;};
const greedy=(n,start,span)=>{let a=[BigInt(start)];while(a.length<n){let x=a[a.length-1]+1n+BigInt(rand(span));while(!b3([...a,x]))x++;a.push(x);}return a;};
function test(P,T,q,t){
const mod=x=>Number(((x%BigInt(q))+BigInt(q))%BigInt(q));
const n=Array(q).fill(0),b=Array(q).fill(0),pairs=[];
for(let i=0;i<P.length;i++){n[mod(P[i])]++;for(let j=i;j<P.length;j++){let v=P[i]+P[j];pairs.push(v);b[mod(v)]++;}}
if(n[t])throw Error("tag occupied");
const E=n.reduce((s,x)=>s+x*(x-1)/2,0),F=b[(2*t)%q],G=b.reduce((s,x)=>s+x*(x-1)/2,0),H=n.reduce((s,x,r)=>s+x*b[(r+t)%q],0);
const R=2*(E+F), L=6*R+1, Q=BigInt(q*L),K=2*G+3*H;
const M=P[P.length-1];let C=3n*M+1n;while(mod(C)!==t)C++;
const dead=new Set(),interval=3n*BigInt(q*R);
function mark(z,target,inds){shortChecks++;let diff=Q*z-target;if(diff<0n)diff=-diff;if(diff<=interval)for(const i of inds)dead.add(i);}
for(let h=0;h<pairs.length;h++)for(let j=h+1;j<pairs.length;j++){
 if(mod(pairs[h])!==mod(pairs[j]))continue;
 for(let i=0;i<T.length;i++)for(let k=0;k<T.length;k++)if(i!==k)mark(T[i]-T[k],pairs[j]-pairs[h],[i,k]);
}
for(const p of P)for(const v of pairs){if(mod(v)!==(mod(p)+t)%q)continue;
 for(let i=0;i<T.length;i++)for(let j=i;j<T.length;j++)for(let k=0;k<T.length;k++)if(k!==i&&k!==j)mark(T[i]+T[j]-T[k],v-p-C,[i,j,k]);
}
if(dead.size>K)throw Error("deletion bound");
let A=P.slice();for(let i=0;i<T.length;i++){if(dead.has(i))continue;let placed=false;for(let r=0;r<=R;r++){trials++;let x=C+Q*T[i]+BigInt(q*r);if(x<=A[A.length-1])throw Error("ordering");if(b3([...A,x])){A.push(x);if(r)nonzero++;placed=true;break;}}if(!placed)throw Error("offset exhaustion");retained++;}
if(!b3(A))throw Error("collision");
cases++;deleted+=dead.size;
}
for(let j=0;j<240;j++){const P=greedy(2+rand(7),0,1+rand(40)),T=greedy(4+rand(9),rand(12),1+rand(30));for(const q of [P.length+1,2*P.length+1]){const tags=Array.from({length:q},(_,i)=>i).filter(t=>!P.some(p=>Number(p%BigInt(q))===t));test(P,T,q,tags[rand(tags.length)]);}}
for(let j=0;j<20;j++){let z=11n, q=5+2*j;test([0n,BigInt(q*13)*z],[0n,1n,4n,16n],q,1);}
return {cases,deleted,retained,trials,nonzero,shortChecks};
}
console.log(JSON.stringify(verifyProfileGraft()));
