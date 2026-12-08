const W=720720,P=[17,19,31],M=W*17*19*31;
const range=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
function tau(n){let ans=1;for(let p=2;p*p<=n;p++){let k=0;while(n%p===0){n/=p;k++}ans*=k+1}return n>1?2*ans:ans}
function pow(b,e,m){let x=1;b%=m;for(;e;e=Math.floor(e/2),b=b*b%m)if(e%2)x=x*b%m;return x}
const cutoff=2*tau(M)-2;
const base=range(1,cutoff).map(j=>gcd(W,j));
function d(c,j){return base[j-1]*P.reduce((a,q,i)=>a*(j%q===c[i]?q:1),1)}
const A=P.map((q,i)=>range(0,q).filter(a=>base.every((g,k)=>2*tau(g*(a===(k+1)%q?q:1))<=k+3)));
const V=[],F=new Map();
for(const a of A[0])for(const b of A[1])for(const c of A[2]){const cell=[a,b,c];let j=1;while(j<cutoff&&2*tau(d(cell,j))<=j+2)j++;if(j===cutoff)V.push(cell);else F.set(j,(F.get(j)||0)+1)}
const T=range(0,720).filter(t=>[19,29].includes(t%30));
const counts={joint_p_t:0,joint_pairs:0,single_p_t:0,single_pairs:0};
const pSet=new Set();
const prod=x=>x.reduce((a,b)=>a*b,1);
const residue=(t,b,a,q)=>(2*pow(5460*b,(t-1)%(q-1),q)+2*pow(a,6,q)+q-2)%q;
for(const t of T){
 const tab=P.map((q,i)=>{const n=Array(q).fill(0),bs=Array.from({length:q},()=>new Set());for(let a=1;a<q;a++)for(let b=1;b<q;b++){const r=residue(t,b,a,q);if(A[i].includes(r)){n[r]++;bs[r].add(b)}}return {n,bs}});
 counts.single_pairs+=prod(tab.map(z=>z.n.reduce((a,b)=>a+b,0)));
 counts.single_p_t+=prod(tab.map(z=>new Set(z.bs.flatMap(s=>[...s])).size));
 const passing=new Set();
 for(const c of V){counts.joint_pairs+=prod(c.map((r,i)=>tab[i].n[r]));for(const a of tab[0].bs[c[0]])for(const b of tab[1].bs[c[1]])for(const e of tab[2].bs[c[2]])passing.add((a*19+b)*31+e)}
 counts.joint_p_t+=passing.size;for(const k of passing)pSet.add(k);
}
const example=P.map((q,i)=>[...new Set(range(1,q).map(a=>residue(29,[1,3,13][i],a,q)).filter(r=>A[i].includes(r)))].sort((a,b)=>a-b));
const rows=new Map();
for(const c of V)for(let j=1;j<3*tau(M)-2;j++){const ps=P.filter((q,i)=>j%q===c[i]);if(ps.length<2)continue;const g=gcd(W,j)*prod(ps);if(j+2>=3*tau(g)||[2,3,5,7,11,13,...P].some(q=>g%q===0&&j+2>=2*tau(g*q)))continue;const k=j+','+g;if(!rows.has(k))rows.set(k,{j,d:g,c:[]});rows.get(k).c.push(c)}
const ell=1080319476566039639939309n,small=[23,29,37,41,43,47,53,59,61],Q=small.reduce((a,b)=>a*BigInt(b),1n);
function modpow(b,e,m){let x=1n;b%=m;while(e>0n){if(e&1n)x=x*b%m;b=b*b%m;e>>=1n}return x}
function bgcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function check(x){if(!x)throw Error('certificate failed')}
check(Q*Q>ell&&(ell-1n)%Q===0n&&small.every(q=>tau(q)===2));check(modpow(2n,ell-1n,ell)===1n);check(small.every(q=>bgcd(modpow(2n,(ell-1n)/BigInt(q),ell)-1n,ell)===1n));check(ell%720n===29n&&ell%11n===3n&&ell%13n===1n);check(2n**512n>ell**6n+1n);
const p=43;check(tau(p)===2);
const cell=P.map(q=>Number((2n*modpow(5460n*BigInt(p),ell-1n,BigInt(q))+2n*modpow(ell,6n,BigInt(q))+BigInt(q)-2n)%BigInt(q)));
check(V.some(c=>String(c)===String(cell)));check((2n*modpow(5460n*BigInt(p),ell-1n,BigInt(W))+2n*modpow(ell,6n,BigInt(W))-2n)%BigInt(W)===0n);
console.log(JSON.stringify({modulus:M,cutoff,single_cells:A,joint_cells:V.length,first_failure_counts:[...F].sort((a,b)=>a[0]-b[0]),t_classes:T.length,initial_p_t:T.length*prod(P.map(q=>q-1)),initial_pairs:T.length*prod(P.map(q=>q-1))**2,counts,p_triples_without_t:pSet.size,example,joint_cofactor_rows:[...rows.values()].sort((a,b)=>a.j-b.j).map(x=>[x.j,x.d,2*tau(x.d),x.j+2,x.c]),prime_certificate:{ell:String(ell),Q:String(Q),factors:small,witness:2,cell,oddpart_divisor_lower:512,budget_bits:(ell**6n-1n).toString(2).length}}));
