const factorial = n => { let r=1n; for(let i=1n; i<=n; i++) r*=i; return r; };
const n = factorial(192n)/(factorial(32n)*factorial(160n));
if(n!==2861517736436550142707282052072092546n || (2n**640n)*(3n**480n)>n*(2n**1280n)) throw Error("Chebyshev packet cost");
for(let k=11n; k<=4096n; k++) if(16n*(1n+7n*(k+1n))+1n>2n**k) throw Error("dyadic density");
console.log(JSON.stringify({choose_192_32:String(n),dyadic_count_cases:4086,integer_packet_cost:true}));
