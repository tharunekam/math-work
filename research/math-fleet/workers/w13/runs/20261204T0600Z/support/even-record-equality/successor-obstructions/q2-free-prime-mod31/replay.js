const W=720720,M=W*31;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function tau(x){let v=1;for(let p=2;p*p<=x;p++){let k=0;while(x%p===0){x/=p;k++}v*=k+1}return x>1?2*v:v}
function power(b,e,p){let a=1;while(e--){a=a*(b%p)%p}return a}
const cut=2*tau(M)-3,bad={},zero={},counts={};
for(let j=1;j<=cut;j++){if(2*tau(gcd(j,W))>j+2)throw Error('baseline');const g=31*gcd(j,W);if(2*tau(g)>j+2&&!(j%31 in bad))bad[j%31]=[j,g,2*tau(g)]}
for(const [j] of Object.values(bad)){if(BigInt(M)**2n>=2n*5460n**6n-BigInt(j)||j>=2*29**6-2)throw Error('size')}
for(const t of [19,29]){counts[t]=[];zero[t]=[];for(let b=1;b<31;b++){let count=0;for(let a=1;a<31;a++){const r=(2*power(5460*b,t-1,31)+2*power(a,6,31)+29)%31;if(!(r in bad))count++}counts[t].push(count);if(count===0)zero[t].push(b)}}
console.log(JSON.stringify({cut,bad,zero,counts,surviving:Object.values(counts).flat().reduce((a,b)=>a+b,0),total:1800}));
