const W=360360;
function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true;}
function pow6(a,p){let t=a*a%p;return t*t%p*t%p;}
let P=[];for(let d=1;d*d<=W;d++)if(W%d===0){for(let v of new Set([d,W/d]))if(v+1>13&&prime(v+1))P.push(v+1);}
P.sort((a,b)=>a-b);
let roots=P.map(p=>{let k=0;for(let a=1;a<p;a++)if((pow6(a,p)+5)%p===0)k++;return [p,k];});
let total=1n,zero=1n,one=0n;for(let [p,k] of roots){let z=BigInt(p-1-k);one=one*z+zero*BigInt(k);zero*=z;total*=BigInt(p-1);}
let classes=[];for(let a=1;a<W*23*29;a+=W)if([2,21].includes(a%23)&&[6,23].includes(a%29))classes.push(a);
const seed=876395521;if(!prime(seed)||seed%W!==1||seed%23!==2||seed%29!==6)throw Error('seed');
if(classes.some(a=>[23,29].some(p=>(13+2*pow6(a%p,p)-2)%p!==1)))throw Error('residue');
console.log(JSON.stringify({primes:P,positive_root_counts:roots.filter(x=>x[1]),total:String(total),zero:String(zero),one:String(one),excluded_all_bases:String(total-zero-one),excluded_ell_divides_r:String(total-zero),explicit_classes:classes,explicit_modulus:W*23*29,prime_seed:seed,trial_division_limit:Math.floor(Math.sqrt(seed))}));
