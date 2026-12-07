const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return a};
const r=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
const plus=(a,b)=>r(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const times=(a,b)=>r(a[0]*b[0],a[1]*b[1]);
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const power=(a,n)=>[a[0]**n,a[1]**n];
const S=r(193n,250n),L2=times(power(S,3n),r(25n,78n)),L4=times(power(S,5n),r(1n,40n));
const tail=times(r(10n*5n,3n),power(r(2n,5n),13n));
const loss=plus(r(51n,100n),plus(times(r(3n,1n),L2),plus(times(r(6n,1n),L4),tail)));
if(!lt(tail,r(1n,5000n))||!lt(loss,r(511n,512n)))throw Error("survivor budget");
const rho=r(457n,1000n);
if(lt(power(plus(r(1n,1n),times(rho,r(1n,1000n))),1000n),r(30n,19n)))throw Error("upper logarithm");
if(!lt(plus(times(r(11112n,10000n),rho),r(2n,2n**20n)),r(51n,100n)))throw Error("outer mass");
let count=0,min=10000n,max=0n;
const check=(t,d)=>{const c=19n*t/(15n*d)+1n,e=c*d;if(!(128n*d<=t&&t<256n*d&&162n<=c&&c<=326n&&19n*t<=15n*e&&7n*e<=9n*t))throw Error("dyadic lattice");min=c<min?c:min;max=c>max?c:max;count++};
for(let m=0n;m<=18n;m++){const d=2n**m;for(let c=161n;c<=327n;c++)for(let delta=-2n;delta<=2n;delta++){const T=15n*d*c/19n+delta;if(128n*d<=T&&T<256n*d)check(T,d)}check(128n*d,d);check(256n*d-1n,d)}
if(10527n>=63n*168n||10527n>=176n*168n)throw Error("final exponent budget");
console.log(JSON.stringify({grid_cases:count,minimum_sample_base:String(min),maximum_sample_base:String(max),tail:tail.map(String),loss:loss.map(String),raised_modulus:10527,raised_density_ceiling:10584,exact_lemma_kernel:null}));
