function primary(){
 const primes=[[11,10,[5],[3]],[31,30,[5],[4]],[13,28,[7],[1]],[29,14,[7],[2]],[211,42,[7],[3]],[421,84,[7],[4]],[71,70,[5,7],[1,5]],[911,70,[5,7],[1,6]],[79,78,[13],[1]],[233,52,[13],[2]],[521,26,[13],[3]],[859,78,[13],[4]],[135721,156,[13],[5]],[131,130,[5,13],[1,6]],[1951,390,[5,13],[1,7]],[2081,130,[5,13],[1,8]],[2731,390,[5,13],[1,9]],[24571,130,[5,13],[1,10]],[866581,390,[5,13],[1,11]],[37928281,390,[5,13],[1,12]]];
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const isprime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 let checks=0;const rows=[];
 for(const [p,P,S,hit] of primes){assert(isprime(p),"prime");let a=0,b=1,table=[];for(let i=0;i<P;i++){table.push(a);[a,b]=[b,(a+b)%p];if(i+1<P)assert(a!==0||b!==1,"period too large")}assert(a===0&&b===1,"period");let q=S.reduce((a,b)=>a*b,1), u0=-1;for(let u=1;u<12*q;u+=12)if(S.every((ell,i)=>u%ell===hit[i])){u0=u;break}assert(u0>0,"no CRT");const z=table[(6*u0)%P];assert(z!==0,"zero");for(let u=1;u<12*q;u+=12)if(S.every(ell=>u%ell!==0)){assert((table[(6*u)%P]===z)===S.every((ell,i)=>u%ell===hit[i]),"hit");checks++}rows.push({p,P,S,hit,z})}
 let M=2n,R=1n;for(const {p,z} of rows){let q=BigInt(p),t=0n;while((R+M*t)%q!==BigInt(z))t++;R+=M*t;M*=q}assert(R<M&&R%2n===1n,"CRT");
 let total=0,avoid=0,union=0,first={5:0,7:0,13:0},hist={},exclusive=Array(rows.length).fill(0),witness=0;
 for(let x=1;x<=4;x++)for(let y=1;y<=6;y++)for(let z=1;z<=12;z++){total++;const v={5:x,7:y,13:z};const hits=rows.map((r,i)=>r.S.every((ell,j)=>v[ell]===r.hit[j])?i:-1).filter(i=>i>=0);hist[hits.length]=(hist[hits.length]||0)+1;union+=hits.length;if(!hits.length){avoid++;if(!witness)for(let u=1;u<12*5*7*13;u+=12)if(u%5===x&&u%7===y&&u%13===z){witness=u;break}}else{const i=Math.min(...hits.map(i=>Math.max(...rows[i].S)));first[i]++;if(hits.length===1)exclusive[hits[0]]++}}
 assert(total===288&&avoid===14,"count");assert(first[5]===144&&first[7]===120&&first[13]===10,"first-failure counts");
 const fiber7=[],fiber13=[];for(let x=1;x<=4;x++){let h7=0,h13=0;for(let y=1;y<=6;y++)if(rows.some(r=>Math.max(...r.S)===7&&r.S.every((ell,j)=>({5:x,7:y})[ell]===r.hit[j])))h7++;for(let y=1;y<=12;y++)if(rows.some(r=>Math.max(...r.S)===13&&r.S.every((ell,j)=>({5:x,13:y})[ell]===r.hit[j])))h13++;fiber7.push(h7);fiber13.push(h13)}
 assert(fiber7.join()==="6,4,4,4"&&fiber13.join()==="12,5,5,5","fiber counts");
 const guard13=[2];assert(guard13.every(x=>fiber13[x-1]<=5),"guard");
 return {rows,modulus:M.toString(),residue:R.toString(),checks,total,avoid,union,hist,first,exclusive,witness,fiber7,fiber13,guard13,delta:["1/2","1/3","7/12"],bound:["0","1/2","0"],certified:"7/144"};
}
function audit(A){
 const assert=(b,m)=>{if(!b)throw Error(m)};const gcd=(a,b)=>b?gcd(b,a%b):a;
 const max=Math.max(...A.rows.map(r=>r.p));const N=Math.floor(Math.sqrt(max));const sieve=Array(N+1).fill(true);sieve[0]=sieve[1]=false;for(let i=2;i*i<=N;i++)if(sieve[i])for(let j=i*i;j<=N;j+=i)sieve[j]=false;
 const primes=sieve.map((x,i)=>x?i:0).filter(Boolean);
 function fib(n,p){if(!n)return[0n,1n];let[a,b]=fib(Math.floor(n/2),p);let c=a*((2n*b-a+p)%p)%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
 let M=2n;for(const r of A.rows){assert(!primes.some(q=>q*q<=r.p&&r.p%q===0),"prime audit");let p=BigInt(r.p);assert(fib(r.P,p).join()==="0,1","period");for(let d=1;d<r.P;d++)if(r.P%d===0)assert(fib(d,p).join()!=="0,1","proper divisor");M*=p;}
 assert(M===BigInt(A.modulus),"modulus");let R=BigInt(A.residue);assert(R<M&&R%2n===1n&&A.rows.every(r=>R%BigInt(r.p)===BigInt(r.z)),"residue");
 const all=[];let checks=0,avoid=0,union=0,first={5:0,7:0,13:0},exclusive=Array(A.rows.length).fill(0),goodPrefixes=new Set();
 for(let u=1;u<12*5*7*13;u+=12)if(gcd(u,5*7*13)===1){let hits=[];for(let i=0;i<A.rows.length;i++){const r=A.rows[i];const b=fib((6*u)%r.P,BigInt(r.p))[0]===BigInt(r.z);assert(b===r.S.every((ell,j)=>u%ell===r.hit[j]),"predicate audit");checks++;if(b)hits.push(i)}let h=hits.map(i=>Math.max(...A.rows[i].S));let b5=h.includes(5),b7=h.includes(7),b13=h.includes(13);all.push([u,b5,b7,b13]);union+=hits.length;if(!b5&&!b7)goodPrefixes.add(u%5);if(!hits.length)avoid++;else{first[Math.min(...h)]++;if(hits.length===1)exclusive[hits[0]]++}}
 assert(all.length===A.total&&avoid===A.avoid&&union===A.union&&JSON.stringify(first)===JSON.stringify(A.first)&&exclusive.join()===A.exclusive.join(),"counts");assert([...goodPrefixes].join()==="2","projected guard");
 // At the distorted hub the two legal values have probability 1/2 each.
 // At x5=1 both later fibers are full, whereas at x5=2 the good values
 // have cardinalities 2 and 7 respectively. Thus the first-failure law
 // under distortion has masses 0,1/2,0 and total success mass 1/2.
 let successful=0,early7=0;
 for(const [u,b5,b7,b13] of all){if(b5)continue;if(u%5===1){assert(b7&&b13,"both full");early7++}else{if(b7||b13)continue;successful++}}
 assert(early7===72&&successful===14,"first-hit");
 assert(14*144===7*288,"sharp fraction");return {status:"PASS",checks,total:all.length,avoid,union,first,exclusive,guard13:[...goodPrefixes],earliest_full_fiber_assignments:early7,certified:"7/144",original_fixed_order:"raw distorted hard-event sum >= 1 for every delta"}
}
const A=primary(),B=audit(A);console.log(JSON.stringify({A,B},null,2));
