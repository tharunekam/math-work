function independent(){
const W=360360, rows={3:229240,5:150696,7:205920,11:196560,13:277200};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const factors=n=>{const m=[];for(let p=2;p*p<=n;p++){let a=0;while(n%p===0){n/=p;a++}if(a)m.push([p,a])}if(n>1)m.push([n,1]);return m};
const tau=n=>factors(n).reduce((a,[p,b])=>a*(b+1),1);
let results=[],residueTests=0,unitTests=0;
for(const p of [3,5,7,11,13]){let hits=[],x=1;for(let e=1;e<=W;e++){x=x*p%W;if(e%2===0){residueTests++;if((x+e-1)%W===0)hits.push(e%W)}}if(hits.length!==1||hits[0]!==rows[p])throw Error("residue");results.push([p,hits[0],gcd(hits[0],W),tau(gcd(hits[0],W))])}
for(const [m,d] of [[8,2],[9,6],[5,4],[7,6],[11,10],[13,12]]){for(let p=0;p<m;p++){if(gcd(p,m)!==1)continue;let x=1;for(let i=0;i<d;i++)x=x*p%m;if(x!==1)throw Error("unit");unitTests++}}
let caps=[];for(const [D,s] of [...results.map(x=>[x[2],1]),[W,1],[W,10]]){let T=tau(D),base=2n**BigInt(T-2),budget=BigInt(D+1)**BigInt(s)+1n;if(base<=budget)throw Error("base");let steps=factors(D).map(([q,a])=>[q,tau(D*q)-T]);for(const [q,d] of steps)if(2n**BigInt(d)<BigInt(q)**BigInt(s))throw Error("growth");caps.push({D,s,T,base:String(base),budget:String(budget),steps,capExponent:Math.floor(T/s)})}
const modpow=(a,e,m)=>{let b=1;while(e){if(e%2)b=b*a%m;a=a*a%m;e=Math.floor(e/2)}return b};
let evenFamilyChecks=0;
const a=425849;
for(let h=4432;h<4452;h++){if(96*(h+4)<a||a%8!==1||(modpow(2,a,45045)+a-1)%45045||(modpow(2,a,17)+a-1)%17)throw Error("family");evenFamilyChecks++}
return {residueTests,unitTests,results,caps,evenFamilyChecks}
}
console.log(JSON.stringify(independent(),null,2));
