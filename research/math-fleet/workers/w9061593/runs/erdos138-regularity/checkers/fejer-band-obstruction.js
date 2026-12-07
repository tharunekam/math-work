"use strict";
const P=(x,n)=>x**BigInt(n), check=(x,m)=>{if(!x)throw Error(m)};
const choose=(n,r)=>{let v=1n;for(let i=1;i<=r;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
function powers(n,d){let S=[n];for(let h=1;h<=d;h++){let v=P(n,h+1);for(let j=0;j<h;j++)v-=choose(h+1,j)*S[j];check(v%BigInt(h+1)===0n,"power-sum division");S[h]=v/BigInt(h+1);}return S;}
for(let n=2n;n<20n;n++)for(let d=0;d<=8;d++)check(powers(n,d)[d]===Array.from({length:Number(n)},(_,i)=>P(BigInt(i),d)).reduce((a,b)=>a+b,0n),"power-sum check");
const T=1n<<18n,q=T**7n,etaDen=1n<<43n,S=powers(q,24);
function moment(k){const den=P(T*q,k);return {n:den+2n*T*S[k],d:den}}
const e=moment(8),s=moment(16),u=moment(24),mix=moment(14);
check((mix.n-mix.d)*(1n<<30n)<mix.d,"seven-sum mixing threshold");
check((e.n-e.d)*5n>e.d && (e.n-e.d)*4n<e.d,"eighth excess is between one fifth and one fourth");
check(s.n<2n*s.d && u.n>=u.d,"balanced high moment comparison");
const keep=T/2n,miss=T-keep;
const tailLowerN=miss*(q/2n),tailLowerD=P(2n*T,8);
check(tailLowerN*1024n>=tailLowerD,"many omitted axes still carry fixed positive mass");
check(tailLowerN*64n*etaDen**2n*s.d**2n*u.n>tailLowerD*s.n**2n*u.d,"incompatible with the eighth-moment cover threshold");
const weightedBoundNum=4n*T**12n+4n*T+8n*q,weightedBoundDen=T**15n;
check(weightedBoundNum*etaDen<weightedBoundDen,"all-shift weighted threshold");
function finite(t,q,b,p){const chars=new Map([[0,{axis:-1,m:0}]]);
for(let j=0;j<t;j++)for(let k=1;k<q;k++)for(const sign of [-1,1]){const m=sign*k, x=(m*b**j%p+p)%p;check(!chars.has(x),"frequency collision");chars.set(x,{axis:j,m});}
let disjoint=0;for(let i=0;i<t;i++)for(let j=0;j<t;j++)if(i!==j){let count=0;for(const [x,a] of chars){if(a.axis===i&&chars.get((p-x)%p).axis===j)count++;}check(count===0,"mixed-axis frequencies");disjoint++;}
return {p,axes:t,fejerLength:q,nontrivialHarmonics:chars.size-1,disjointOrderedAxisPairs:disjoint};}
console.log(JSON.stringify({parameterizedWitness:{axes:T.toString(),fejerLength:q.toString(),density:"2^-126",relativeEighthExcess:"strictly between 1/5 and 1/4",missingAtLeastHalfAxesGivesTailAtLeast:"1/1024",physicalWeightedTransportBound:"strictly below 2^-43 for every shift",allowedRelativeError:"2^-43"},exactSmallCyclicSupports:[finite(3,9,64,65537),finite(4,7,64,2147483647)],powerSumIdentitiesChecked:18*9},null,2));
