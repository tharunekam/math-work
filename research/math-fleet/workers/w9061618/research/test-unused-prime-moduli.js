// Worst-case guarantee for all choices of one coordinate prime in each octave.
// Removing the smallest p in every octave removes the largest factor p/(p-1).
function check(h,m){if(!h)throw Error(m);}
const top=65536,prime=new Uint8Array(top+1).fill(1);prime[0]=prime[1]=0;
for(let p=2;p*p<=top;p++)if(prime[p])for(let n=p*p;n<=top;n+=p)prime[n]=0;
let M=2n,phi=1n,count=1,unusedSum=0.5,coordinateSum=0,rows=[];
for(let j=0;j<15;j++){
  const ps=[];for(let p=2**(j+1)+1;p<=2**(j+2);p++)if(prime[p])ps.push(p);
  check(ps.length>0,'empty octave');const q=ps[0];
  coordinateSum+=1/q;
  for(const p of ps.slice(1)){M*=BigInt(p);phi*=BigInt(p-1);count++;unusedSum+=1/p;}
  const ratio=Number(1000000n*M/phi)/1000000;
  for(const p of ps)check((M%BigInt(p)===0n)===(p!==q),'incorrect coordinate avoidance');
  check(coordinateSum<1 && ratio+1e-6>=1+unusedSum,'reciprocal comparison');
  rows.push({upper:2**(j+2),coordinate:q,remaining_primes:count,
    modulus_bits:M.toString(2).length,minimum_ratio_lower:ratio});
}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
let alternatives=0;
const blocks=[[3],[5,7],[11,13],[17,19,23,29,31],[37,41,43,47,53,59,61]];
function choose(i,dropped){
  if(i<blocks.length){for(const q of blocks[i])choose(i+1,[...dropped,q]);return;}
  let z=1n,t=1n;
  for(let p=2;p<=64;p++)if(prime[p]&&!dropped.includes(p)){z*=BigInt(p);t*=BigInt(p-1);}
  check(Number(z*1000000n/t)/1000000>=rows[4].minimum_ratio_lower,'another schedule is worse');
  for(const q of dropped)check(gcd(z,BigInt(q))===1n,'not coprime');alternatives++;
}
choose(0,[]);
let totient_checks=0,physical_unit_classes=0;
for(let m=1;m<=512;m++){
  const cop=[];for(let t=0;t<m;t++) if(gcd(t,m)===1)cop.push(t);
  let calc=m;for(let p=2;p<=m;p++)if(prime[p]&&m%p===0)calc=calc/p*(p-1);
  check(cop.length===calc,'totient');
  const labels=[];for(let p=2;p<=1024;p++)if(prime[p]&&gcd(m,p)===1)labels.push(p);
  const f=Array(m).fill(0);for(const p of labels)f[p%m]++;
  const t=cop.reduce((a,b)=>f[a]>=f[b]?a:b);
  check(labels.length<=calc*f[t] && gcd(t,m)===1,'most populous unit class');
  physical_unit_classes+=f[t];totient_checks++;
}
console.log(JSON.stringify({worst_case_small_schedules:alternatives,totient_checks,heaviest_labels_summed:physical_unit_classes,dyadic_worst_case:rows}));
