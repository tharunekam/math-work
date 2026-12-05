// Exact rational positive Taylor certificate for the beta-integral bound.
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function reduced(a,b){const g=gcd(a,b);return [a/g,b/g];}
function times(a,b){return reduced(a[0]*b[0],a[1]*b[1]);}
function plus(a,b){return reduced(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
let coefficient=[1n,1n],sum=[0n,1n];const records=[];
for(let j=0;j<=6;j++){
  if(j)coefficient=times(coefficient,[BigInt(4*j-1),BigInt(4*j)]);
  sum=plus(sum,times(coefficient,[1n,2n**BigInt(j)*BigInt(4*j+1)]));
  if(j!==2&&j!==6)continue;
  const [u,v]=times(sum,[4n,1n]),[p,q]=j===2?[1n,1n]:[509n,500n];
  const margin=8n*u**4n*q**2n-54n**2n*v**4n*p**2n;
  if(margin<=0n)throw Error('nonpositive strict margin');
  records.push({j,R:[String(u),String(v)],cubic_lower:[String(p),String(q)],margin:String(margin)});
}
console.log(JSON.stringify(records,null,2));
