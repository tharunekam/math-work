// Node 18+ or any ECMAScript runtime with BigInt, no dependencies.
function choose(n, r) {
  if (r < 0 || n < BigInt(r)) return 0n;
  let v = 1n;
  for (let j = 1; j <= r; ++j) v = v * (n - BigInt(r-j)) / BigInt(j);
  return v;
}
const rows=[];
for (let k=5; k<=417; k+=2) {
  const h=k-2, K=k*(k-1)/2, scale=1n<<BigInt(K);
  const n=k===5 ? 13n : BigInt(3*k-5)*((1n<<BigInt((k-5)/2))+1n)+1n;
  const C2=choose(n-BigInt(k),h);
  const D=choose(n,k)-choose(n-BigInt(k),k)-BigInt(k)*choose(n-BigInt(k),k-1);
  if(D < BigInt(K)*C2 || 2n*D < scale) throw Error('odd criterion '+k);
  // 693148 / 10^6 > log(2). 694 / 1000 is also enough at every k>=187.
  if(k>=187 && 1000n*C2 < 694n*scale) throw Error('star lower '+k);
  if(k===185 && 1000000n*D >= 693147n*BigInt(K)*(scale-1n)) throw Error('last star upper');
  if(k<=15 || (k>=181 && k<=191)) rows.push({k,n:n.toString(),K,
    degree:k<=15?D.toString():null,
    exactDegreeOverK2K_floor_million:(1000000n*D/(BigInt(K)*scale)).toString()});
}
// Exact bounds 693147/1e6 < log(2) < 694/1000 and 2718/1000 < e < 3.
// log(2) = 2 sum_(j>=0) 1/((2j+1)3^(2j+1)).
let den=1n,num=0n;
for(let j=0n;j<6n;j++){const d=(2n*j+1n)*3n**(2n*j+1n);num=num*d+2n*den;den*=d;}
if(num*1000000n<=693147n*den)throw Error('log lower');
// Dropping all remaining odd factors dominates the tail by (9/4)·3^(-13).
if(1000n*(4n*3n**13n*num+9n*den)>=694n*den*4n*3n**13n)throw Error('log upper');
let factorial=1n, partial=1n;
for(let j=1n;j<=6n;j++){factorial*=j;partial=partial*j+1n;}
if(1000n*partial<=2718n*factorial)throw Error('e lower');
// Tail from 1/7! is bounded by (1/7!)/(1-1/8).
if(49n*partial+8n>=147n*factorial)throw Error('e upper');
if(4077n**416n < 6n*416n*4000n**416n) throw Error('analytic tail');
console.log(JSON.stringify({finite_odd_profile_k:[5,417],total_odd_inputs:207,
  star_excluded_odd_inputs:[187,417],last_balanced_star_allows_k:185,
  tail_base:416,tail_e_lower:'2718/1000',tail_ratio:'4077/4000',rows},null,2));
