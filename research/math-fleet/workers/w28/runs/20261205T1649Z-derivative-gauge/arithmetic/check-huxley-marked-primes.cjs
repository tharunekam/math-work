"use strict";
function prothMarkedControls(){
 const shift=1024n,P2=1n<<shift,small=[];
 for(let j=3;j<2000;j+=2)if(small.every(p=>j%p))small.push(j);
 function jac(a,n){let res=1;while(a){while((a&1n)===0n){a>>=1n;let m=n%8n;if(m===3n||m===5n)res=-res;}[a,n]=[n,a];if((a&3n)===3n&&(n&3n)===3n)res=-res;a%=n;}return n===1n?res:0;}
 function power(a,k,n){let s=1n;while(k){if(k&1n)s=s*a%n;a=a*a%n;k>>=1n;}return s;}
 let certified=[];
 for(let k=10001;k<=90001&&certified.length<4;k+=2){
  const p=P2*BigInt(k)+1n;if(small.some(t=>p%BigInt(t)===0n))continue;
  let a=2n;while(a<64n&&jac(a,p)!==-1)a++;
  if(a<64n&&power(a,(p-1n)/2n,p)===p-1n)certified.push({k,a:Number(a),p});
 }
 if(certified.length<4)throw Error("insufficient certified primes");
 function root(n,e){let z=1n<<BigInt(Math.ceil(n.toString(2).length/Number(e))),w;for(;;){w=((e-1n)*z+n/z**(e-1n))/e;if(w>=z)return z;z=w;}}
 const proof=[];for(const [i,j,k] of [[0,1,3],[0,2,3],[1,2,3]]){
  const r=certified[i].p,p=certified[j].p,B=certified[k].p,m=r*p*B,phi=(r-1n)*(p-1n)*(B-1n),t=2n*p*p*root(p,3n);
  // The chosen centre is x=a/b. All subsequent comparisons are rational.
  const a=phi*t-m,b=m*t;
  const defectC=B=>b*(B-1n)-a*B;
  const den=defectC(B),qn=b*(B-1n),qd=den,un=r*qd-qn;
  const vn=p*(p-1n)*b,vd=p*b+a*t;
  if(!(a>0n&&a<b&&r*2n>=p&&B>p&&p*p*b<=a*t&&vn>0n&&vn<=vd))throw Error("eligibility");
  // q^(2/3)>uv, exactly, whereas uv beats even a conservative Huxley threshold.
  const znum=un*vn,zden=qd*vd;
  if(znum**3n*qd**2n>=zden**3n*qn**2n)throw Error("elementary resolution still sufficient");
  // log q < bit length of p. Raise to 208 to avoid transcendental approximations.
  const logBound=BigInt(p.toString(2).length), mult=4n*logBound**3n;
  if(znum**208n*qd**131n<=(mult*zden)**208n*qn**131n)throw Error("resolution bound");
  if(t>p**2n*root(p**77n,208n)/(2n*logBound**3n))throw Error("terminal upper cutoff");
  proof.push({smaller_prime_k:certified[i].k,larger_prime_k:certified[j].k,other_prime_k:certified[k].k,strictly_below_cube_root_product:true,above_four_times_Huxley_threshold:true,eligible_terminal_with_larger_unmarked_prime:true});
 }
 return {prime_form:"k * 2^1024 + 1",certified_primes:certified.map(({k,a,p})=>({k,proth_witness:a,bits:p.toString(2).length})),terminal_time:"2 p^2 floor(cuberoot(p))",centre:"phi(m)/m - 1/T_m",exact_examples:proof};
}
if(require.main===module) console.log(JSON.stringify(prothMarkedControls(),null,2));
module.exports={prothMarkedControls};
