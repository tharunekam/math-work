function auxiliaryOrders(n,upper,degrees){
 const bit=new Uint8Array(Math.floor(upper/2)+1),result=Object.fromEntries(degrees.map(d=>[d,[]]));
 const ds=new Set(degrees),max=Math.max(...degrees);let primeCount=1,tested=0;
 for(let p=3;p*p<=upper;p+=2)if(!bit[p>>1])for(let k=p*p;k<=upper;k+=2*p)bit[k>>1]=1;
 function exactMul(a,b,p){if(p<=94906265)return a*b%p;const low=b%32768,k=(b-low)/32768;return (((a*k)%p)*32768+a*low)%p;}
 for(let p=3;p<=upper;p+=2){if(bit[p>>1])continue;primeCount++;if(!degrees.some(d=>(p-1)%d===0))continue;tested++;const v=Number(n%BigInt(p));if(!v)continue;
  let x=1;for(let d=1;d<=max;d++){x=exactMul(x,v,p);if(x===1){if(ds.has(d))result[d].push(p);break;}}}
 for(const [k,qs] of Object.entries(result))for(const p of qs){const m=BigInt(p),v=n%m;let x=1n,j=0;do{x=x*v%m;j++;}while(x!==1n&&j<=Number(k));if(j!==Number(k)||x!==1n)throw Error("order verification");}
 return {upper,degrees,prime_count:primeCount,eligible_candidates:tested,orders:result};
}
module.exports={auxiliaryOrders};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8")),base=read("1119-partial-orders.json"),hint=read("1119-higher-auxiliary-through-120m.json");const v=auxiliaryOrders(BigInt(base.cofactor),hint.upper,hint.degrees);if(JSON.stringify(v)!==JSON.stringify(hint))throw Error("higher order census mismatch");console.log(v.prime_count,v.eligible_candidates);}
