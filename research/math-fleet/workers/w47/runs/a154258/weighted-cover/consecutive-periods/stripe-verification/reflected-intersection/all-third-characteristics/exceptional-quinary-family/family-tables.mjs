import {readFileSync} from 'node:fs';
const d=JSON.parse(readFileSync('binary-masses.json'));
const S=1n<<60n;
function insist(v,msg){if(!v)throw Error(msg);}
function gcd(a,b){return b?gcd(b,a%b):a;}
function stateGCD(n){let a=0n,b=1n;for(let i=0;i<6*n;i++)[a,b]=[b,a+b];return gcd(a,b-1n);}
function complete(n,factors){
 let x=stateGCD(n);for(const q of [2,5])if(n%q===0){const prev=stateGCD(n/q);for(let g=gcd(x,prev);g>1n;g=gcd(x,prev))x/=g;}
 insist(factors.reduce((u,p)=>u*BigInt(p),1n)===x,'factor product');
 for(const n of factors){insist(Number.isSafeInteger(n),'integer range');for(let j=2;j*j<=n;j++)insist(n%j!==0,'trial primality');}
 return String(x);
}
function fibers(p,q,I,J,k,thresh) {
 const P=BigInt(p),f=[0n,1n];while(f.length<=12*q*Math.max(I,J)+12)f.push((f.at(-1)+f.at(-2))%P);
 const high=new Map;let labels=0,peak=0,ge=0;
 for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k){
  for(let a=0;a<I;a++)for(let b=0;b<J;b++){const m=new Map;
   for(let u=a;u<I*q;u+=I)for(let v=b;v<J*q;v+=J){
    const r=(f[2*h+12*u]+f[2*g+12*v]**2n)%P;m.set(r,(m.get(r)||0)+1);}
   for(const [r,n] of m){peak=Math.max(peak,n);if(n>=thresh){const arr=high.get(r)||[];arr.push(labels);high.set(r,arr);ge++;}}
   labels++;
  }}
 return {peak,labels,high,ge};
}
const f100=[401,601,570601,87129547172401],p100=complete(100,f100),p20=complete(20,[41,2521]);
const d100=[],finite=[],binary=[];
for(let k=0;k<2;k++){
 for(const p of f100){const v=fibers(p,25,2,2,k,626);
  insist(v.peak<=12,'quinary second layer');d100.push({k,p,peak:v.peak,denominator:625});}
 for(const [p,n] of [[41,20],[2521,20],[241,40],[2161,40],[20641,40],[1601,80],[3041,80],[23735900452321,80],[107,12],[103681,24],[10749957121,48]]){
  let q=n%3===0?3:5, I=Math.max(2,n/(2*q)),J=Math.max(2,n/(4*q)),threshold=q===3?2:3;
  const v=fibers(p,q,I,J,k,threshold),nmax=Math.max(0,...[...v.high.values()].map(a=>a.length));
  if(![41,107].includes(p))insist(32*nmax<=v.labels,'finite exceptional subtype density');else insist(8*nmax<=v.labels,'special subtype density');
  finite.push({parity:k,p,n,threshold,peak:v.peak,maximum_high_binary_subtypes:nmax,all_binary_subtypes:v.labels});
 }
 const labels=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)for(let a=0;a<2;a++)for(let b=0;b<2;b++)labels.push([h,g,a,b]);
 const fs=[3,7,23].map(p=>{const f=[0,1];while(f.length<61)f.push((f.at(-1)+f.at(-2))%p);return f;});
 const low=labels.map(([h,g,a,b])=>{const values=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)values.push([3,7,23].map((p,x)=>(fs[x][2*h+12*i]+fs[x][2*g+12*j]**2)%p));return Array.from({length:483},(_,v)=>values.filter(x=>x[0]!==v%3&&x[1]!==Math.floor(v/3)%7&&x[2]!==Math.floor(v/21)).length);});
 let min=S,mingap=S,tests=0;const heavy=fibers(41,5,2,2,k,3).high;
 for(const r of [[],...heavy.values()]){const excluded=new Set(r);for(let j=0;j<483;j++){
  let used=0,m=0;for(let i=0;i<64;i++)if(excluded.has(i))used+=low[i][j];else if(low[i][j])m++;
  const mass=BigInt(d.survival[k])+BigInt(d.prefix[k][j]-1112)*S/4096n-BigInt(used)*S/256n;
  const gap=mass-BigInt(Math.max(32,m))*S/1024n;
  if(mass<min)min=mass;if(gap<mingap)mingap=gap;tests++;}}
 insist(mingap>0n,'good mass');
 binary.push({parity:k,tests,minimum_mass:String(min),minimum_gap_over_joint_requirement:String(mingap)});
}
console.log(JSON.stringify({primitive_d20:p20,primitive_d100:p100,second_layer:d100,finite_third:finite,single_41_condition:binary}));
