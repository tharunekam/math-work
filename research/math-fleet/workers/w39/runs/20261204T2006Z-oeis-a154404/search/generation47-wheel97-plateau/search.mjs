function search(){
 const A=14000000000000000000n,B=16000000000000000000n,ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97],width=512,keep=256;
 const cmp=(a,b)=>a<b?-1:a>b?1:0;
 let f=[0n,1n],c=[1n,1n];while(f.at(-1)<=B)f.push(f.at(-1)+f.at(-2));while(c.at(-1)<=B){let t=BigInt(c.length-1);c.push(c.at(-1)*(4n*t+2n)/(t+2n));}
 let inv=new Map();for(let a of f.slice(2))for(let b of c.slice(1)){let s=a+b;if(s+3n<=B)inv.set(s,(inv.get(s)||0)+1);}
 let bounds=[A,...[...inv.keys()].map(x=>x+3n).filter(x=>A<x&&x<B),B].sort(cmp),a=A,b=A;
 for(let i=1;i<bounds.length;i++)if(bounds[i]-bounds[i-1]>b-a){a=bounds[i-1];b=bounds[i];}
 const lo=a+1024n,hi=b-1n,h=[...inv.keys()].filter(x=>x+3n<=lo).sort(cmp);
 if(h.length!==[...inv.keys()].filter(x=>x+3n<=hi).length||lo-h.at(-1)<=97n||hi>=1n<<64n)throw Error("plateau");
 const pc=x=>{let t=x.toString(16),k=0;const tbl=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];for(let i=0;i<t.length;i++){let j=t.charCodeAt(i);k+=tbl[j<=57?j-48:j-87];}return k;};
 const full=(1n<<BigInt(h.length))-1n,masks=new Map();
 for(let q of ps){let mm=Array(q).fill(full),Q=BigInt(q);for(let i=0;i<h.length;i++)mm[Number(h[i]%Q)]^=1n<<BigInt(i);masks.set(q,mm);}
 let M=1n,states=[{r:0n,z:full,k:h.length}];
 const sortState=(x,y)=>x.k-y.k||cmp(x.r,y.r);
 for(let q of ps.filter(x=>x<=43)){let Q=BigInt(q),m=masks.get(q),next=[[],[]];for(let {r,z} of states)for(let j=0;j<q;j++){let rr=r+BigInt(j)*M,zz=z&m[Number(rr%Q)];next[Number(rr%2n)].push({r:rr,z:zz,k:pc(zz)});}states=next.flatMap(arr=>arr.sort(sortState).slice(0,width));M*=Q;}
 const mod=(x,m)=>(x%m+m)%m;
 let candidates=[[],[]],considered=0,screenHist={};
 for(let {r,z} of states)for(let n=lo+mod(r-lo,M);n<=hi;n+=M){let zz=z;for(let q of ps.filter(x=>x>43))zz&=masks.get(q)[Number(n%BigInt(q))];let k=pc(zz);considered++;screenHist[k]=(screenHist[k]||0)+1;candidates[Number(n%2n)].push({r:n,z:zz,k});}
 const selected=candidates.flatMap(arr=>arr.sort(sortState).slice(0,keep));
 function pow(a,d,n){let r=1n;while(d){if(d&1n)r=r*a%n;a=a*a%n;d>>=1n;}return r;}
 function prime(n){if(n<2n)return false;for(let q of ps){let p=BigInt(q);if(n%p===0n)return n===p;}let d=n-1n,k=0;while(!(d&1n)){d>>=1n;k++;}for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){a%=n;if(!a)continue;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let i=1;i<k;i++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;}return true;}
 let rows=[],hist={},min=Infinity,minI=Infinity,tests=0,witnesses=0,triples=0;
 for(let {r:n,z,k} of selected){let ids=[];for(let i=0;i<h.length;i++)if((z>>BigInt(i))&1n){tests++;if(prime(n-h[i]))ids.push(i);}let count=ids.length,I=ids.reduce((s,i)=>s+inv.get(h[i]),0);min=Math.min(min,count);minI=Math.min(minI,I);witnesses+=count;triples+=I;hist[count]=(hist[count]||0)+1;rows.push([String(n),k,ids]);}
 return {lo:String(lo),hi:String(hi),wheel:ps,modulus43:String(M),width,keep,classes:states.map(x=>String(x.r)),considered,screenHist,shifts:h.map(String),rows,summary:{targets:rows.length,min_distinct:min,min_indexed:minI,tests,witnesses,triples,hist,minimizers:rows.filter(x=>x[2].length===min).map(x=>x[0]),minSurvivors:Math.min(...rows.map(x=>x[1])),maxSurvivors:Math.max(...rows.map(x=>x[1]))}};
}
function audit(out){
 const lo=BigInt(out.lo),hi=BigInt(out.hi),M=BigInt(out.modulus43),ps=out.wheel;
 const F=n=>{if(!n)return [0n,1n];let [a,b]=F(n>>1),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]};
 let fs=[],cs=[];for(let i=2;;i++){let x=F(i)[0];if(x>hi)break;fs.push(x);}for(let t=1;;t++){let x=1n;for(let j=1;j<=t;j++)x=x*BigInt(t+j)/BigInt(j);x/=BigInt(t+1);if(x>hi)break;cs.push(x);}
 let inv=new Map();for(let f of fs)for(let c of cs){let x=f+c;if(x+3n<=hi){if(x+3n>lo)throw Error("activation");inv.set(x,(inv.get(x)||0)+1);}}
 let h=[...inv.keys()].sort((a,b)=>a<b?-1:a>b?1:0);if(h.map(String).join()!==out.shifts.join())throw Error("inventory");
 const gcd=(a,b)=>{a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;};
 const W=ps.reduce((a,b)=>a*BigInt(b),1n),m43=ps.filter(x=>x<=43).reduce((a,b)=>a*BigInt(b),1n);
 if(m43!==M||hi>=1n<<64n||lo-h.at(-1)<=97n)throw Error("bound");
 const classes=new Set(out.classes);if(classes.size!==out.classes.length)throw Error("classes");
 let seen=new Set(),tests=0,min=Infinity,minI=Infinity,witnesses=0,triples=0;
 function prime(n){let bs=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];if(n<2n)return false;for(let a of bs)if(n%a===0n)return n===a;let d=n-1n,k=0;while(d%2n===0n){d/=2n;k++;}for(let a of bs){let x=1n;for(let bit of d.toString(2)){x=x*x%n;if(bit==="1")x=x*a%n;}if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<k;j++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;}return true;}
 for(let [nn,screen,ids] of out.rows){let n=BigInt(nn);if(seen.has(nn)||n<lo||n>hi||!classes.has(String(n%M)))throw Error("target class");seen.add(nn);let exact=[],survivors=0;for(let i=0;i<h.length;i++){let p=n-h[i];if(gcd(p,W)!==1n)continue;survivors++;tests++;if(prime(p))exact.push(i);}if(screen!==survivors||exact.join()!==ids.join())throw Error("mismatch");let k=exact.length,I=exact.reduce((s,i)=>s+inv.get(h[i]),0);min=Math.min(min,k);minI=Math.min(minI,I);witnesses+=k;triples+=I;}
 let s=out.summary;if(seen.size!==s.targets||tests!==s.tests||min!==s.min_distinct||minI!==s.min_indexed||witnesses!==s.witnesses||triples!==s.triples)throw Error("aggregate");
 return {status:"PASS",targets:seen.size,tests,min_distinct:min,min_indexed:minI,witnesses,triples,shifts:h.length,classes:classes.size};
}
const out=search();console.log(JSON.stringify({out,verification:audit(out)}));
