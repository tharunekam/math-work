// Exact scale, error, and endpoint checks for the split-block bounds.
import assert from "node:assert/strict";
const pow=(x,n)=>BigInt(x)**BigInt(n);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function frac(a,b){const d=gcd(a,b);return[a/d,b/d];}
const plus=([a,b],[c,d])=>frac(a*d+b*c,b*d);
const times=([a,b],[c,d])=>frac(a*c,b*d);
const le=([a,b],[c,d])=>a*d<=b*c;
const outer=frac(49n**3n*200n,50n**3n*6n*99n);
const fourth=frac(49n**5n,50n**5n*40n);
const largest=plus(times([1388n,1000n],[1n,5n]),[2n,2048n]);
const middle=plus(times([1388n,1000n],[7n,16n]),[2n,2048n]);
assert(le(largest,[3n,10n]) && le([3n,10n],outer));
assert(13n*263n**16n>20n*256n**16n);
assert(le(middle,[61n,100n]) && le(plus([61n,100n],fourth),times([2n,1n],outer)));
const cases=[
  {degree:8,name:"low terminal scale",power:72,modulus_two:407,modulus_x:551,H_two:17},
  {degree:8,name:"high terminal scale",power:24,modulus_two:110,modulus_x:158,H_two:17},
  {degree:7,name:"low terminal scale",power:240,modulus_two:1111,modulus_x:1591,H_two:18},
  {degree:7,name:"intermediate terminal scale",power:72,modulus_two:467,modulus_x:467,H_two:18},
  {degree:7,name:"high terminal scale",power:24,modulus_two:110,modulus_x:158,H_two:18},
];
for(const row of cases){
  const {degree,power,modulus_two,modulus_x,H_two}=row;
  assert(power%3===0);
  row.survivor_x=degree*power-power/3;
  row.excess_x=row.survivor_x-modulus_x;
  assert(row.excess_x>=1);
  assert(pow(2,(H_two-9)*power)>pow(2,modulus_two)*pow(108,power/3));
}
const patch=(degree,thresholds)=>thresholds.map(([constant,power,bits])=>constant+(power-degree)*bits);
assert(Math.max(...patch(8,[[15,15,512],[14,10,2048]]))===4110);
assert(Math.max(...patch(7,[[15,15,512],[14,10,2048]]))===6158);
console.log(JSON.stringify({large_cutoff:"2^2048",outer_mass_comparison:largest.map(String),
  intermediate_mass_comparison:middle.map(String),top_cubic_loss:outer.map(String),
  fourth_loss:fourth.map(String),cases,patch_constants:{eighth:4110,seventh:6158},
  independent_direct_arithmetic:true,whole_eighth_kernel:false,whole_seventh_kernel:false},null,2));
