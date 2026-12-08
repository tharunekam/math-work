const W=360360,M=15567552000,J=[1,2,3,4,5,6,8,9,10,12,16,18,20,24], P=[2,3,5,7,11,13];
const gcd=(a,b)=>{a=Math.abs(a);while(b)[a,b]=[b,a%b];return a};
const tau=n=>{let t=1;for(let p=2;p*p<=n;p++){let e=1;while(n%p===0){n/=p;e++}t*=e}return n>1?2*t:t};
const rows={"1":[1],"2":[2],"3":[3],"4":[4],"5":[5,25],"6":[6],"8":[16],"9":[9,27,81],"10":[10,50],"12":[12],"16":[8],"18":[18,54,162],"20":[20,100],"24":[96]};
let passing=0,strict=0,profiles=new Set(),strictProfiles=new Set(),witnesses={};
// independent CRT-coordinate count, as opposed to Python enumeration of multiples of W.
for(let n2=56;n2<512;n2+=64)for(let n3=0;n3<243;n3+=9)for(let n5=0;n5<125;n5+=5){let ds=J.map(j=>gcd(n2-j,512)*gcd(n3-j,243)*gcd(n5-j,125)*gcd(j,7*11*13));if(!ds.every((d,i)=>rows[J[i]].includes(d)))continue;passing++;profiles.add(ds.join(','));if(ds.every((d,i)=>J[i]<=8||2*tau(d)<J[i]+2)){strict++;strictProfiles.add(ds.join(','))}}
for(const j of J)for(const d of rows[j])if(j!==16&&Math.floor((j+2)/tau(d))===3){let p=P.find(p=>Array.from({length:p},(_,x)=>(d*x*x+j)%p).every(Boolean));if(!p)throw Error('missing witness');witnesses[`${j}:${d}`]=p}
if([0,1,2,3,4].some(x=>x*x%5===3)||[0,1,2,3,4,5,6].some(x=>x*x*x%7===5))throw Error('power witness');
function modpow(a,e,m){let z=1n;while(e){if(e&1n)z=z*a%m;a=a*a%m;e>>=1n}return z}
let a0=220349n,p=29n,m=BigInt(M),N=Number((modpow(2n,a0,m)*p*p+3n*a0+1n)%m);let K=2*tau(M),fails=[];for(let j=1;j<=K;j++)if(2*tau(gcd(N-j,M))>j+2)fails.push(j);let a=a0;while(a%(p*p)!==5n)a+=m;
if(passing!==4400||strict!==3312||profiles.size!==20||strictProfiles.size!==12||fails.length||N%W||N%64!==56||(modpow(2n,a,8n*p*p)*p*p+3n*a-15n)%(8n*p*p)!==0n)throw Error('mismatch');
const output={M,N,W,failures:fails,paired_checks:K,passing,profiles:profiles.size,rows,seed_a:Number(a),seed_p:Number(p),strict_lifts:strict,strict_profiles:strictProfiles.size,witnesses};console.log(JSON.stringify(output));
