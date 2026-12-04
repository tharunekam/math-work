const D={5:[641n],6:[274177n],7:[59649589127497217n],8:[1238926361552897n],9:[2424833n,7455602825647884208337395736200454918783366342657n],10:[45592577n,6487031809n,4659775785220018543264560743076778192897n],11:[319489n,974849n,167988556341760475137n,3560841906445833920513n]};
const gcd=(a,b)=>{while(b!==0n){[a,b]=[b,a%b]}return a};
const powmod=(a,b,m)=>{let c=1n;while(b){if(b&1n)c=c*a%m;a=a*a%m;b>>=1n}return c};
const chk=(b,msg)=>{if(!b)throw Error(msg)};
function split(i){let f=(1n<<(1n<<BigInt(i)))+1n;let arr=D[i]??[];let m=arr.reduce((a,b)=>a*b,1n);chk(f%m===0n&&f/m>1n,"split");return [...arr,f/m]}
let base=Array.from({length:12},(_,i)=>split(i)).flat();
chk(base.length===25&&base.reduce((a,b)=>a*b,1n)===(1n<<4096n)-1n,"base");
let pairs=0;function checkPairs(xs){for(let i=0;i<xs.length;i++){chk(xs[i]>1n,"positive");for(let j=0;j<i;j++){chk(gcd(xs[i],xs[j])===1n,"coprime");pairs++}}}
checkPairs(base);
const cases=[];for(let t of [12,13,14])for(let u of [1,3,5,19,31]){
let xs=u===1?[]:[(1n<<BigInt(u))-1n];let I=u.toString(2).length-1;
for(let i=0;i<t;i++){let f=(1n<<(1n<<BigInt(i)))+1n,g=(1n<<(BigInt(u)<<BigInt(i)))+1n;chk(g%f===0n,"F divides G");xs.push(...split(i));if(u>1&&i>=I){chk(gcd(f,BigInt(u))===1n&&g/f>1n&&gcd(f,g/f)===1n,"quotient");xs.push(g/f)}}
let count=t+13+(u>1?1+Math.max(0,t-I):0);chk(xs.length===count,"count");checkPairs(xs);let n=(1n<<(BigInt(u)<<BigInt(t)))-1n;chk(n%xs.reduce((a,b)=>a*b,1n)===0n,"divides");cases.push([t,u,count])}
let M=765765n;chk(powmod(2n,120n,M)===1n,"period");
let families=[];for(let [u,p] of [[1,478603],[19,1012106377]]){let P=BigInt(p);for(let d=2n;d*d<=P;d++)chk(P%d!==0n,"prime");for(let h=0;h<20;h++){let t=12+120*h;let a=BigInt(u)<<BigInt(t);chk((powmod(2n,a,M)*P+2n*a)%M===0n&&a%120n===BigInt(u*4096)%120n&&a%32n===0n,"progression");let cnt=t+13+(u>1?1+Math.max(0,t-(u.toString(2).length-1)):0);chk((1n<<BigInt(cnt))>2n*a+P+2n,"margin")}let a=u*4096,cnt=25+(u>1?1+Math.max(0,12-(u.toString(2).length-1)):0);families.push({u,p,a,factor_count:cnt,lower:Number(1n<<BigInt(cnt)),budget:2*a+p+2})}
text({base_factor_count:base.length,chain_cases:cases,progressions_checked:40,families,pairwise_gcd_checks:pairs})
