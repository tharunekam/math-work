const assert = (x,msg) => {if (!x) throw Error(msg)};
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const powmod=(a,n,m)=>{let r=1n;for(;n;n>>=1n,a=a*a%m)if(n&1n)r=r*a%m;return r};
const shifts=B=>{let f=[1,2];while(f.at(-1)<=B)f.push(f.at(-1)+f.at(-2));let s=new Set;for(let x of f)for(let y of f)if(x+y*y<=B&&(x%2||y%2))s.add(x+y*y);return [...s]};
const spf=n=>{for(let q=2;q*q<=n;q++)if(n%q===0)return q;return n};
const verify=rows=>rows.map(([B,a,ks,w])=>{
const F=1n<<BigInt(a),k=BigInt(ks),m=F*k+1n,targets=shifts(B),all=shifts(2*B);
assert(k>0n&&k<F&&k%2n===1n,'Proth form');
assert(powmod(BigInt(w),(m-1n)/2n,m)===m-1n,'Proth certificate');
const diffs=new Set;
let pairs=0;
for(let h0 of targets)for(let h of all)if(Math.abs(h-h0)<=B&&(h-h0)%2===0){diffs.add(h-h0);pairs++}
let P=BigInt(2*(B+1));for(let d of diffs)if(d!==0&&d!==2){let q=BigInt(spf(Math.abs(d-1)));P=P/gcd(P,q)*q}
const A=P-1n,D=A*A-2n,Q=P*D,b=Q-A;
assert(m%Q===b&&gcd(b,Q)===1n,'class');
assert(BigInt(B)<2n*m+1n,'H2 domain');
for(let d of diffs){const r=m*m-BigInt(d),q=d===0?m:d===2?D:BigInt(spf(Math.abs(d-1)));assert(q>1n&&q<r&&r%q===0n,'proper divisor')}
return {B,a,k:ks,w,m:m.toString(),Q:Q.toString(),b:b.toString(),targets:targets.length,signed_displacements:diffs.size,target_shift_pairs:pairs,digits:m.toString().length}
});
const rows=[[16,71,"3527355911296282065",19],[32,126,"319244843856501041705947258821518235",41],[64,244,"28247474815687688831952781604813869735944175423694961235373945073706155",71],[128,498,"4255627957906355819553378267550228106719890494712605712720872097328176973164408376531728491751661995556826048174234646278256529566820180773692671095",137]];
console.log(JSON.stringify(verify(rows),null,2));
