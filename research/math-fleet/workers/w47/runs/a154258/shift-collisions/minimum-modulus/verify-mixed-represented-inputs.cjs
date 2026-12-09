const a=2519391598452n,m=23329213966905n;
function gcd(x,y){return y===0n?x:gcd(y,x%y)}
function prime(n){if(n<2n)return false;if(n%2n===0n)return n===2n;for(let d=3n;d*d<=n;d+=2n)if(n%d===0n)return false;return true}
const rows=[[0,5n,2,3,4n,95836247466067n],[1,4n,4,2,1n,25848605565353n]];
const f=[0n,1n,1n,2n,3n];
for(const [par,d,s,t,k,p] of rows){const r=a+BigInt(par)*m,n=a+k*m;if(f[s]+f[t]**2n!==d||!(f[s]%2n||f[t]%2n)||gcd(r-d,2n*m)!==1n||n%2n!==BigInt(par)||p+d!==n||!prime(p))throw Error("seed check");console.log(par,n.toString(),p.toString(),s,t)}
