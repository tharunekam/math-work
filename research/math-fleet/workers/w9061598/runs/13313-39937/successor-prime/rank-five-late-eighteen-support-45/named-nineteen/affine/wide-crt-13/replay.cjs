function wideCRT(h,lo,hi){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const primes=[7,29,41,53,61,73,89,5,17,37,97,101,109,113,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,137];
 const ap=[29,37,41,53,61,101],bp=[7,5,17,73,89,97,109],used=new Set([...ap,...bp]),rest=primes.filter(x=>!used.has(x));
 lo=BigInt(lo);hi=BigInt(hi);if(![1,3].includes(h)||lo<0n||hi<lo)throw Error("invalid range");
 const pow=(x,e,p)=>{let y=1;while(e){if(e%2)y=y*x%p;x=x*x%p;e=Math.floor(e/2);}return y;};
 const masks=new Map();for(const p of primes){const e=(p-1)/(p%4===1?4:2),target=pow(Number(C%BigInt(p)),e,p),v=new Uint8Array(p);
 for(let k=0;k<p;k++){const r=(13313+39936*k)%p;if(r&&pow(r,h*e,p)===target)v[k]=1;}if(v.reduce((a,b)=>a+b,0)!==e)throw Error("wrong class");masks.set(p,v);}
 function wheel(ps){let M=1,v=new Float64Array([0]);for(const p of ps){const m=masks.get(p),lifts=Array.from({length:p},(_,i)=>Array.from({length:p},(_,k)=>k).filter(k=>m[(i+(M%p)*k)%p])),y=new Float64Array(v.length*lifts[0].length);let n=0;for(const u of v)for(const k of lifts[u%p])y[n++]=u+M*k;if(n!==y.length)throw Error("CRT-wheel cardinality");M*=p;v=y;}return {M,v};}
 const A=wheel(ap),B=wheel(bp);let a=BigInt(A.M),b=BigInt(B.M),u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("non-coprime CRT moduli");const BM=BigInt(B.M),mi=(u%BM+BM)%BM;
 for(let i=0;i<B.v.length;i++)B.v[i]=Number(BigInt(B.v[i])*mi%BM);B.v.sort();
 const filters=[];for(let i=0;i<rest.length;i+=3){const ps=rest.slice(i,i+3),M=ps.reduce((a,b)=>a*b,1),v=new Uint8Array(M);v.fill(1);for(const p of ps){const t=masks.get(p);for(let k=0;k<M;k++)if(!t[k%p])v[k]=0;}filters.push({M,v});}
 const lower=(v,x)=>{let l=0,r=v.length;while(l<r){const k=(l+r)>>>1;if(v[k]<x)l=k+1;else r=k;}return l;};
 const MA=BigInt(A.M),lq=Number(lo/MA),lr=Number(lo%MA),hq=Number(hi/MA),hr=Number(hi%MA);
 for(const f of filters){f.step=A.M%f.M;if(!Number.isSafeInteger((hq+1)*f.step+f.M))throw Error("filter product unsafe");}
 return {n:A.v.length,run(first,end){
 if(!(Number.isSafeInteger(first)&&Number.isSafeInteger(end)&&0<=first&&first<end&&end<=A.v.length))throw Error("sector");
 const rows=[],pass=filters.map(()=>0);let merged=0;
 for(let i=first;i<end;i++){
 const u=A.v[i],L=lq+(u<lr?1:0),R=hq-(u>hr?1:0);if(R<L)continue;
 const s=Number(BigInt(u)*mi%BM),left=L+s,right=R+s,um=filters.map(f=>u%f.M);
 for(let shift=Math.floor(left/B.M)*B.M;shift<=right;shift+=B.M){
 const l=lower(B.v,Math.max(0,left-shift)),r=lower(B.v,Math.min(B.M,right-shift+1));merged+=r-l;
 for(let j=l;j<r;j++){const t=B.v[j]+shift-s;let f=0;while(f<filters.length&&filters[f].v[(um[f]+filters[f].step*t)%filters[f].M])pass[f++]++;
 if(f!==filters.length)continue;const k=BigInt(u)+MA*BigInt(t);if(k<lo||k>hi||!primes.every(p=>masks.get(p)[Number(k%BigInt(p))]))throw Error("survivor verification");
 const n=13313n+39936n*k,rem=C%n;if(!rem)throw Error("actual r factor "+n);rows.push([String(k),String(n),String(rem)]);}}}
 rows.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
 return {h,lo:String(lo),hi:String(hi),first,end,A:{mod:A.M,entries:A.v.length},B:{mod:B.M,entries:B.v.length},filters:filters.map(x=>x.M),merged,pass,rows};}};}
module.exports=wideCRT;
