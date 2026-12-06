function gcd(a,b){return b?gcd(b,a%b):a}
let tested=0;
for(let n=19;n<=111;n+=2){const U=Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1&&i!==1&&i!==n-1);
 for(const d of U)for(const s of U){const K=[0,1,-1,d,-d],A=new Set;for(const a of K)for(const b of K)A.add(((a+s*b)%n+n)%n);if(A.size<11)throw Error([n,d,s,A.size]);tested++;}}
if(tested!==151344)throw Error("input count");console.log("All "+tested+" symmetric unit sumsets have size at least eleven.");
