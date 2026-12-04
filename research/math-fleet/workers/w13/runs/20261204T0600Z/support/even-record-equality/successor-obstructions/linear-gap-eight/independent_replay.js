function replay(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const factors=x=>{const f=[];for(let d=2;d*d<=x;d+=(d===2?1:2)){if(x%d===0){let e=0;while(x%d===0){x/=d;e++}f.push([d,e])}}if(x>1)f.push([x,1]);return f};
 const tau=x=>factors(x).reduce((v,[p,e])=>v*(e+1),1);
 const prime=x=>x>1&&factors(x).length===1&&factors(x)[0][1]===1;
 const val=(x,p)=>{let e=0;while(x%p===0){x/=p;e++}return e};
 const ties=[];const checked_j=100000;
 for(let j=1;j<=checked_j;j++){
  const d=2**val(j+8,2)*(j/2**val(j,2)), t=2*tau(d);
  assert(t<=j+2&& (j<=8||t<=j+1),"bound "+j);
  if(t===j+2)ties.push(j);
 }
 assert(ties.join(",")==="2,4,6,8","ties");
 const W=360360,L=49008960,A=L/64,ell=19;
 const p_modulus=4*A*ell;
 // Enumerate small CRT offsets independently of modular inverse.
 let p_residue=-1;
 for(let i=0;i<4*ell;i++){const p=(A-1)/2+i*A;if(p%4===3&&p%ell===1){assert(p_residue===-1,"CRT uniqueness");p_residue=p}}
 assert(gcd(p_residue,p_modulus)===1,"reduced");
 let p=p_residue;while(p<=6*ell+1||!prime(p))p+=p_modulus;
 const n=16*p+8,q=(p-1)/6;
 assert(n%W===0&&n%64===56&&n%A===0&&q%ell===0&&q>ell&&gcd(q,96)===1,"example CRT");
 const tau_n_minus_8=tau(n-8),tau_n_minus_24=tau(n-24),paired_shift_cutoff=2*tau(L)-2;
 assert(tau_n_minus_8===10&&tau_n_minus_24>26,"actual failure");
 for(let j=1;j<=paired_shift_cutoff;j++){const t=2*tau(gcd(n-j,L));assert(t<=j+2&&(j<=8||t<=j+1),"example sieve "+j)}
 const margins={};for(const d of [16,32,96,192,288])margins[d]=tau(d);
 assert(JSON.stringify(margins)==='{"16":5,"32":6,"96":12,"192":14,"288":18}',"margins");
 const J=128,B=Math.max(6,...Array.from({length:J},(_,i)=>1+val(i+9,2)));
 let odd=1n;
 for(let l=3;l<=J;l+=2)if(prime(l)){let e=1;while(l**e<=J)e++;odd*=BigInt(l)**BigInt(e)}
 const LJ=(2n**BigInt(B))*odd;let N0=0n;
 while(N0%(2n**BigInt(B))!==2n**BigInt(B)-8n)N0+=odd;
 const biggcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a};
 for(let j=1;j<=J;j++){
  const dj=BigInt(2**val(j+8,2)*(j/2**val(j,2)));
  assert((N0-BigInt(j))%dj===0n&&LJ%dj===0n,"integrality");
  assert(biggcd((N0-BigInt(j))/dj,LJ/dj)===1n,"primitive "+j)
 }
 return {checked_j,ties,margins,threshold:288**2+24,example:{A,L,ell,p_residue,p_modulus,p,n,q,factor_n_minus_24:factors(n-24),tau_n_minus_8,tau_n_minus_24,paired_shift_cutoff},finite_tuple_valuation_check:{J,B,forms:J,modulus_decimal_digits:String(LJ).length},status:"PASS"};
}
console.log(JSON.stringify(replay()));
