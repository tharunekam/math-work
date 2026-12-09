function countExtreme(plan){
const {k,parity,upper,maxP}=plan,cap=BigInt(upper)+1n,ps=[],pref=[1n];
for(let p=2;p<=maxP;p++){let ok=true;for(const q of ps){if(q*q>p)break;if(p%q===0){ok=false;break;}}if(ok)ps.push(p);}
if(parity)ps.shift();
for(const p of ps)pref.push(pref.at(-1)*BigInt(p));
let supports=0,sides=0,maxMultiple=0;
function rec(i,left,rem,containsTwo){
 if(left===1){
  for(let t=i;t<ps.length&&BigInt(ps[t])<=rem;t++){const q=Number(rem/BigInt(ps[t]));supports++;sides+=parity?Math.ceil(q/2):containsTwo||ps[t]===2?q:Math.floor(q/2);maxMultiple=Math.max(maxMultiple,q);}
  return;
 }
 for(let t=i;t+left<=ps.length;t++){if(pref[t+left]>rem*pref[t])break;rec(t+1,left-1,rem/BigInt(ps[t]),containsTwo||ps[t]===2);}
}
rec(0,k,cap,false);return {supports,sides,maxMultiple};}
if (require.main === module) {
  const fs = require("node:fs");
  const plans = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  for(const p of plans) console.log(JSON.stringify({n:p.n,parity:p.parity,...countExtreme(p)}));
}
module.exports = { countExtreme };
