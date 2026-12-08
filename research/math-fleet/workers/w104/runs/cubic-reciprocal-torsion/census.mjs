function compute(){
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const mu=n=>{let s=1;for(let p=2;p*p<=n;p++){if(n%p===0){n/=p;s=-s;if(n%p===0)return 0}}return n>1?-s:s};
const pow2=n=>1n<<BigInt(n);
let relative=[],ambient=[];
for(let r=3;r<256;r+=2){
 const N=pow2(r)-1n,divs=[];
 for(let s=1;s<=r;s++)if(r%s===0)divs.push([BigInt(mu(r/s)),pow2(s)-1n]);
 let pairs=0,units=0,hits=0,unitHits=0,orbits=0n;
 for(let a=1;a<r;a++)for(let b=a+1;b<r;b++){
  pairs++;let d=1n+pow2(a)+pow2(b);let unit=gcd(d,N)===1n;units+=Number(unit);
  let D=gcd(d-2n,N);if(D===1n)continue;
  let H=divs.reduce((v,[m,M])=>v+m*gcd(D,M),0n);
  if(H<0n||H%BigInt(2*r)!==0n)throw Error("count invariant");
  if(H){hits++;unitHits+=Number(unit);orbits+=H/BigInt(2*r)}
 }
 relative.push({r,pairs,units,hits,unitHits,orbits:String(orbits)});
}
for(let n=4;n<=256;n+=2){
 let r=n;while(r%2===0)r/=2;let N=pow2(n)-1n,M=pow2(r)-1n;
 let pairs=0,units=0,oddBad=0,fullBad=0,max=0n,shifts=null;
 for(let a=1;a<n;a+=2)for(let b=a+2;b<n;b+=2){
  pairs++;let d=1n+pow2(a)+pow2(b);if(gcd(d,N)!==1n)continue;
  units++;let D=gcd(d-2n,N);
  if(D%3n!==0n)throw Error("3 divides");
  oddBad+=Number(gcd(d-2n,M)>1n);fullBad+=Number(D>3n);
  if(D+1n>max){max=D+1n;shifts=[a,b]}
 }
 ambient.push({n,r,pairs,units,oddBad,fullBad,max:String(max),shifts});
}
return {relative,ambient};
}
console.log(JSON.stringify(compute(),null,2));
