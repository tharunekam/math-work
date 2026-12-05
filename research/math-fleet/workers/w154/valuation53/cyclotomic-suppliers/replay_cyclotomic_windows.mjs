function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a}
function f(a,b=1n){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]}
const mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]);
const inv=a=>[a[1],a[0]];
const core=[3,5,7,13,127,211,421],extras=[[3301,8191,16381,26407],[3391,6781,13567,53887],[3391,8191,13567,16381],[3391,8191,13567,27127]];
const centers=[f(5,4),f(4,5),f(16,13),f(13,16)],Q=f(3932160,3932159);
const S=1n<<120n,rounded=(n,d)=>(n+d-1n)/d;
const rows=extras.map((extra)=>{let room=f(2);for(const p of [...core,...extra])room=mul(room,f(p,p+1));const wins=centers.map((c,i)=>{const scale=i%2?f(2):f(1);return [mul(scale,mul(c,inv(Q))),mul(scale,mul(c,mul(Q,room)))]});return {extra,room,wins,first:[null,null,null,null]};});
let low=S,high=S,ambiguous=0,normalizationFallbacks=0;
for(let t=0;t<69000;t++){
 for(const row of rows)for(let i=0;i<4;i++){if(row.first[i]!==null)continue;const [a,b]=row.wins[i];if(high*a[1]<a[0]*S || low*b[1]>b[0]*S)continue; if(low*a[1]>=a[0]*S && high*b[1]<=b[0]*S){row.first[i]=t;continue}ambiguous++;const p=53n**BigInt(t),den=1n<<BigInt(p.toString(2).length-1);if(p*a[1]>=a[0]*den && p*b[1]<=b[0]*den)row.first[i]=t;}
 if(rows.every(r=>r.first.every(x=>x!==null)))break;
 let u=53n*low,v=53n*high;
 if(u<64n*S&&v>=64n*S){const p=53n**BigInt(t+1),den=1n<<BigInt(p.toString(2).length-1);low=p*S/den;high=rounded(p*S,den);normalizationFallbacks++;continue;}
 const d=u>=64n*S?64n:32n;
 low=u/d;high=rounded(v,d);
}
console.log(JSON.stringify({method:"outward-rounded normalized 120-bit intervals, with exact fallback at a boundary",ambiguous,normalizationFallbacks,rows:rows.map(r=>({extra:r.extra,room:r.room.map(String),first:r.first}))}, null, 2));
