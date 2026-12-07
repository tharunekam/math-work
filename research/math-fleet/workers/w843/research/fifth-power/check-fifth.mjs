const factorial = n => { let r=1n; for(let i=1n; i<=n; i++) r*=i; return r; };
const n = factorial(192n)/(factorial(32n)*factorial(160n));
if(n!==2861517736436550142707282052072092546n || (2n**640n)*(3n**480n)>n*(2n**1280n)) throw Error("Chebyshev packet cost");
for(let k=11n; k<=4096n; k++) if(16n*(1n+7n*(k+1n))+1n>2n**k) throw Error("dyadic density");
console.log(JSON.stringify({choose_192_32:String(n),dyadic_count_cases:4086,integer_packet_cost:true}));

const gcd = (a,b) => b===0n?a:gcd(b,a%b);
class Q {
  constructor(n,d=1n){ n=BigInt(n); d=BigInt(d); if(d<=0n)throw Error("denominator");let g=gcd(n<0n?-n:n,d);this.n=n/g;this.d=d/g; }
  plus(v){return new Q(this.n*v.d+v.n*this.d,this.d*v.d)}
  times(v){return new Q(this.n*v.n,this.d*v.d)}
  power(n){return new Q(this.n**BigInt(n),this.d**BigInt(n))}
  le(v){return this.n*v.d<=this.d*v.n}
  lt(v){return this.n*v.d<this.d*v.n}
  show(){return this.n+"/"+this.d}
}
const q=(n,d=1)=>new Q(n,d), S=q(193,250), E2=S.power(3).times(q(25,78)), E4=S.power(5).times(q(1,40)), tail=q(2).times(q(81,256)).times(q(3,56).power(4)).times(q(56,53)), C=q(11112,10000), epsilon=q(2,2**20);
const limits=[[5,4],[3,2],[43,25],[183,100],[39,20],[2,1]], cut=[null,[8,5,472,1000],[4,3,289,1000],[50,43,152,1000],[200,183,9,100],[40,39,1,39]],outer=[S,q(53,100),q(33,100),q(18,100),q(11,100),q(29,1000)],twos=[1,2,3,4,0,1],secondZero=[0,0,0,0,1,1],coef=[1159,967,871,823,775,583];
if(!C.times(q(693147181,1000000000)).plus(q(2,2048)).lt(S))throw Error("full block");
if(!q(1).plus(q(-193,250)).plus(S.power(2).times(q(1,2))).plus(S.times(q(-1,200))).le(q(1)))throw Error("bad denominator");
if(!q(13,25).le(q(1).plus(q(-193,250)).plus(S.power(2).times(q(1,2))).plus(S.times(q(-1,200)))))throw Error("rank-two denominator");
if(!q(1,3).le(q(13,25).plus(S.power(3).times(q(-1,6)))))throw Error("rank-four denominator");
const rows=[];
for(let i=0;i<6;i++){
  if(i){const [a,b,c,d]=cut[i],r=q(c,d);if(i<5&&!q(a,b).le(q(1).plus(r.times(q(1,256))).power(256)))throw Error("log upper"); if(!C.times(r).plus(epsilon).le(outer[i]))throw Error("outer correction");}
  const z=secondZero[i],t=twos[i], budget=outer[i].plus(S.times(q(z))).plus(E2.times(q(t))).plus(E4.times(q(9-t-z))).plus(tail);
  if(!budget.lt(q(511,512)))throw Error("sieve loss");
  const [a,b]=limits[i],exp=384*b+coef[i]*a,degree=79*24*b;if(exp>degree)throw Error("fifth degree");
  const order=j=>j===0||j<=z?0:j<=z+t?1:j<10?2:2+Math.floor((j-1)/2);
  let E=0n; for(let k=0;k<=150;k++){if(k>=10){let correct=384n*E+768n*BigInt(k)+(k%2?2816n:2560n);if(correct!==BigInt(coef[i])*2n**BigInt(k))throw Error("coefficient");}E=2n*E+BigInt(4*order(k));}
  rows.push({regime:i+1,lattice:[a,b],coefficient:coef[i],loss:budget.show(),raised_modulus_exponent:exp,degree_ceiling:degree});
}
console.log(JSON.stringify(rows));
