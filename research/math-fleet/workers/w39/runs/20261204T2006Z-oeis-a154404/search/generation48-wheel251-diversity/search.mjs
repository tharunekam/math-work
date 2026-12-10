function primary(){
 const A=11000000000000000001n,B=11999999999999999999n,width=1024,keep=1024,P=251;
 const cmp=(a,b)=>a<b?-1:a>b?1:0,mod=(a,b)=>(a%b+b)%b;
 const ps=[];for(let x=2;x<=P;x++)if(!ps.some(p=>p*p<=x&&x%p===0))ps.push(x);
 const fs=[1n,2n],cs=[1n];while(fs.at(-1)<=B)fs.push(fs.at(-1)+fs.at(-2));for(let k=1n;cs.at(-1)<=B;k++)cs.push(cs.at(-1)*(4n*k+2n)/(k+2n));
 const inv=new Map();for(let f of fs)for(let c of cs){let x=f+c;if(x+3n<=B)inv.set(x,(inv.get(x)||0)+1);}
 const bounds=[A,...[...inv.keys()].map(x=>x+3n).filter(x=>A<x&&x<B),B+1n].sort(cmp);let lo=A,hi=A;
 for(let i=1;i<bounds.length;i++)if(bounds[i]-bounds[i-1]>hi-lo+1n){lo=bounds[i-1];hi=bounds[i]-1n;}
 lo+=1024n;
 const h=[...inv.keys()].filter(x=>x+3n<=lo).sort(cmp);
 if(lo-h.at(-1)<=BigInt(P)||[...inv.keys()].filter(x=>x+3n<=hi).length!==h.length||hi>=1n<<64n)throw Error("plateau");
 const full=(1n<<BigInt(h.length))-1n, masks=new Map();
 for(let q of ps){let m=Array(q).fill(full);for(let i=0;i<h.length;i++)m[Number(h[i]%BigInt(q))]^=1n<<BigInt(i);masks.set(q,m);}
 const pc=x=>{let s=x.toString(16),a=0;const tab=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];for(let i=0;i<s.length;i++){let j=s.charCodeAt(i);a+=tab[j<58?j-48:j-87];}return a;};
 const rank=(a,b)=>a.k-b.k||cmp(a.r,b.r);
 let M=1n,states=[{r:0n,z:full,k:h.length}];
 for(let q of ps.filter(q=>q<=43)){let Q=BigInt(q),next=[[],[]],m=masks.get(q);for(let {r,z} of states)for(let j=0;j<q;j++){let rr=r+BigInt(j)*M,zz=z&m[Number(rr%Q)];next[Number(rr%2n)].push({r:rr,z:zz,k:pc(zz)});}states=next.flatMap(a=>a.sort(rank).slice(0,width));M*=Q;}
 // Retain both pure survivor ranking and a diversity ranking: the best lift per distinct CRT class.
 const tail=ps.filter(q=>q>43).map(q=>[BigInt(q),masks.get(q)]), candidates=[[],[]], classBest=[[],[]];let considered=0;
 for(let {r,z} of states){let best=null;for(let n=lo+mod(r-lo,M);n<=hi;n+=M){let zz=z;for(let [q,m] of tail)zz&=m[Number(n%q)];let row={r:n,z:zz,k:pc(zz),class:String(r)};considered++;candidates[Number(n%2n)].push(row);if(best===null||rank(row,best)<0)best=row;}if(best)classBest[Number(best.r%2n)].push(best);}
 let selected=[];for(let parity=0;parity<2;parity++){let seen=new Set();for(let row of [...candidates[parity].sort(rank).slice(0,keep),...classBest[parity].sort(rank).slice(0,keep)])if(!seen.has(String(row.r))){seen.add(String(row.r));selected.push(row);}}
 const pow=(a,d,n)=>{let r=1n;while(d){if(d&1n)r=r*a%n;a=a*a%n;d>>=1n;}return r;};
 function prime(n){if(n<2n)return false;let d=n-1n,k=0;while(!(d&1n)){d>>=1n;k++;}for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){a%=n;if(a===0n)continue;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let i=1;i<k;i++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;}return true;}
 let rows=[],tests=0,witnesses=0,triples=0,min=Infinity,mi=Infinity,hist={};
 for(let {r:n,z,k} of selected){let ids=[];for(let i=0;i<h.length;i++)if((z>>BigInt(i))&1n){tests++;if(prime(n-h[i]))ids.push(i);}let t=ids.reduce((s,i)=>s+inv.get(h[i]),0);min=Math.min(min,ids.length);mi=Math.min(mi,t);hist[ids.length]=(hist[ids.length]||0)+1;witnesses+=ids.length;triples+=t;rows.push([String(n),k,ids]);}
 return {band:[String(A),String(B)],lo:String(lo),hi:String(hi),wheel:ps,modulus43:String(M),width,keep,classes:states.map(x=>String(x.r)),considered,shifts:h.map(String),rows,summary:{targets:rows.length,min_distinct:min,min_indexed:mi,tests,witnesses,triples,hist,minimizers:rows.filter(x=>x[2].length===min).map(x=>x[0]),selected_classes:new Set(selected.map(x=>x.class)).size,minimum_survivors:Math.min(...rows.map(x=>x[1]))}};
}
function audit(out){
 const lo=BigInt(out.lo),hi=BigInt(out.hi),M=BigInt(out.modulus43),ps=out.wheel;
 const F=n=>{if(!n)return [0n,1n];let [a,b]=F(n>>1),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d];};
 let fs=[],cs=[];for(let i=2;;i++){let x=F(i)[0];if(x>hi)break;fs.push(x);}for(let t=1;;t++){let x=1n;for(let j=1;j<=t;j++)x=x*BigInt(t+j)/BigInt(j);x/=BigInt(t+1);if(x>hi)break;cs.push(x);}
 let inv=new Map();for(let f of fs)for(let c of cs){let x=f+c;if(x+3n<=hi){if(x+3n>lo)throw Error("activation");inv.set(x,(inv.get(x)||0)+1);}}
 const h=[...inv.keys()].sort((a,b)=>a<b?-1:a>b?1:0);if(h.map(String).join()!==out.shifts.join())throw Error("inventory");
 let sieve=Array(252).fill(true);sieve[0]=sieve[1]=false;for(let p=2;p*p<=251;p++)if(sieve[p])for(let j=p*p;j<=251;j+=p)sieve[j]=false;let qs=sieve.flatMap((v,i)=>v?[i]:[]);if(qs.join()!==ps.join()||qs.filter(x=>x<=43).reduce((a,b)=>a*BigInt(b),1n)!==M||hi>=1n<<64n||lo-h.at(-1)<=251n)throw Error("bound");
 // Use exact gcd against the complete wheel independently of bitsets.
 const W=qs.reduce((a,b)=>a*BigInt(b),1n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 function prime(n){let bs=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n],d=n-1n,k=0;while(d%2n===0n){d/=2n;k++;}for(let a of bs){let x=1n;for(let bit of d.toString(2)){x=x*x%n;if(bit==="1")x=x*a%n;}if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<k;j++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;}return true;}
 const classes=new Set(out.classes),seen=new Set();let tests=0,witnesses=0,triples=0,min=Infinity,mi=Infinity;
 if(classes.size!==out.classes.length)throw Error("classes");
 for(let [nn,screen,ids] of out.rows){let n=BigInt(nn);if(n<lo||n>hi||seen.has(nn)||!classes.has(String(n%M)))throw Error("row");seen.add(nn);let exact=[],count=0;for(let i=0;i<h.length;i++){let p=n-h[i];if(gcd(p,W)!==1n)continue;count++;tests++;if(prime(p))exact.push(i);}if(count!==screen||exact.join()!==ids.join())throw Error("row mismatch "+nn);let k=exact.length,I=exact.reduce((s,i)=>s+inv.get(h[i]),0);min=Math.min(min,k);mi=Math.min(mi,I);witnesses+=k;triples+=I;}
 let s=out.summary;if(s.targets!==seen.size||s.tests!==tests||s.witnesses!==witnesses||s.triples!==triples||s.min_distinct!==min||s.min_indexed!==mi)throw Error("aggregate");
 return {status:"PASS",targets:seen.size,tests,witnesses,triples,min_distinct:min,min_indexed:mi,shifts:h.length,classes:classes.size};
}
const out=primary();console.log(JSON.stringify({out,verification:audit(out)}));
