function isPrime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}

function block(start,k){let out=[];for(let p=start+(1-start%4+4)%4;out.length<k;p+=4)if(isPrime(p)){for(let b=1;b*b*2<=p;b++){let a=Math.sqrt(p-b*b);if(Number.isInteger(a)){out.push([a,b]);break}}}return out}

function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a<0n?-a:a}

function norm(x,y){return x*x+y*y}

function points(pairs,mode){let P=pairs.reduce((v,[a,b])=>v*BigInt(a*a+b*b),1n), A=[[0n,0n,0]],B=[[0n,0n,0]];
for(let j=0;j<pairs.length;j++){let [a,b]=pairs[j].map(BigInt),c=P/(a*a+b*b);
let turn=mode==="axis"?0:(j%2), u=turn?[0n,a*c]:[a*c,0n],v=turn?[-b*c,0n]:[0n,b*c];
let extend=(S,w)=>S.flatMap(([x,y,t])=>[[x+w[0],y+w[1],t],[x-w[0],y-w[1],t+(1<<j)]]);
A=extend(A,u);B=extend(B,v)}
return {P,A,B,primes:pairs.map(([a,b])=>a*a+b*b)}}

function measure(A,B,P,primes){let labels=new Set(),g=0n,R=0n,stats=[{max:0,collisions:0,collidingPins:0},{max:0,collisions:0,collidingPins:0}],checks=0,sharp=0,triples=0;for(let [x,y] of [...A,...B]){let L=norm(x,y);if(L>R)R=L}
if(new Set([...A,...B].map(([x,y])=>x+","+y)).size!==A.length+B.length)throw Error("not disjoint");
for(let side=0;side<2;side++){let S=side?B:A,T=side?A:B;
for(let [x,y] of S){let m=new Map();for(let z of T){let L=norm(x-z[0],y-z[1]);if(!L||L%P)throw Error("invalid label");if(!side){labels.add(L);g=gcd(g,L)}let fiber=m.get(L);if(!fiber)m.set(L,[z]);else fiber.push(z)}
let max=0;for(let F of m.values()){let h=F.length;max=Math.max(max,h);stats[side].collisions+=h*(h-1)/2;
for(let i=0;i<h;i++)for(let j=i+1;j<h;j++){let delta=norm(F[i][0]-F[j][0],F[i][1]-F[j][1]);for(let l=0;l<primes.length;l++){let p=BigInt(primes[l]);let same=((F[i][2]^F[j][2])&(1<<l))===0;if(same){if(delta%(p*p*p))throw Error("cube");if(delta%(p*p*p*p))sharp++}else if(delta%p===0n)throw Error("different tag");checks++}}
for(let i=0;i<h;i++)for(let j=i+1;j<h;j++)for(let k=j+1;k<h;k++){let a=F[i],b=F[j],c=F[k],det=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);if(!det||det%P)throw Error("triangle");for(let l=0;l<primes.length;l++){let p=BigInt(primes[l]),mask=1<<l;if(!(((a[2]^b[2])|(a[2]^c[2]))&mask)&&det%(p*p*p))throw Error("triple cube")}triples++}
}stats[side].max=Math.max(stats[side].max,max);if(max>1)stats[side].collidingPins++}}
return {n:A.length,K:labels.size,gcd:String(g),P:String(P),radius2:String(R),subperiod:R<P*P,ratioRadius:Number(R)/Number(P*P),stats,checks,sharp,triples}}

function grid(n){let m=Math.ceil(Math.sqrt(2*n)),A=[],B=[];for(let x=0;x<m;x++)for(let y=0;y<m;y++)((x+y)%2?B:A).push([BigInt(x),BigInt(y),0]);return measure(A.slice(0,n),B.slice(0,n),1n,[]).K}

function run(){let pools=[[[2,1],[3,2],[4,1],[5,2]],[[2,1],[3,2],...block(1000,4)], [...block(100,4),...block(100000,4)], [...block(10000,5),...block(10000000,5)]],out=[];
for(let pairs of pools)for(let mode of ["axis","rotated"]){let {P,A,B,primes}=points(pairs,mode);let n=A.length;let r=measure(A,B,P,primes);out.push({pairs,mode,mask:"full",...r,gridK:grid(n)});
let cmp=(a,b)=>{let c=norm(a[0],a[1])-norm(b[0],b[1]);return c<0n?-1:c>0n?1:a[2]-b[2]};A.sort(cmp);B.sort(cmp);n=Math.floor(n/2);out.push({pairs,mode,mask:"shortest-half",...measure(A.slice(0,n),B.slice(0,n),P,primes),gridK:grid(n)})}
return out}

console.log(JSON.stringify(run(),null,2));
