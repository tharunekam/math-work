function replay(){
const W=360360;function gcd(a,b){while(b){let z=a%b;a=b;b=z}return a}function pow(a,e,m){let v=1;for(let i=0;i<e;i++)v=v*(a%m)%m;return v}
let units=[];for(let a=1;a<W;a++)if(gcd(a,W)==1)units.push(a);
let patterns=[];for(let [q,b,d] of [[7,10,3],[11,6,3],[7,30,4],[11,30,4]]){let s=units.slice(),c=[];for(let m of [8,9,5,7,11,13]){s=s.filter(a=>(q*pow(b*a,60+(a-1)%60,m)+2*pow(a,d,m)-2)%m===0);c.push(s.length)}patterns.push([q,b,d,c])}
let q7_cubic=[],q11_cubic=[],fourth=[];
for(let a=1;a<=12;a++){q7_cubic.push((7*pow(10*a,4,13)+2*pow(a,3,13))%13);q11_cubic.push((11+2*pow(a,3,13))%13)}
for(let q of [7,11]){let pairs=[];for(let a=1;a<13;a++)for(let s=0;s<13;s++)if((q*s*s+2*a**4)%13===2)pairs.push([a,s]);fourth.push([q,pairs])}
if(patterns.some(x=>x[3][5]!==0)||q7_cubic.includes(2)||q11_cubic.includes(2)||fourth.some(x=>x[1].some(y=>y[1]!==0)))throw Error("failed");
return {units:units.length,patterns,q7_cubic,q11_cubic,fourth,base_size:[7*2**16,(9*17)**2]}}
console.log(JSON.stringify(replay()));
