import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";
const u=new URL("verify_stationary_resource_percent.mjs",import.meta.url),b=readFileSync(u);if(createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")!=="cf31c50a099704bed66eabc9abd7f25f65a3db69")throw Error("one-percent verifier pin");const old=JSON.parse(execFileSync(process.execPath,[fileURLToPath(u)],{encoding:"utf8"}));if(old.uniformFloor!=="alpha/100")throw Error("replay");
function check(){let grid=0;for(let i=0;i<=100;i++){const a=BigInt(100+i),d=100n;const lhs=4n*(8n*d*a+9n*(a-d)**2n)*(a+d),rhs=75n*d*a*a;if(lhs>rhs)throw Error("rectangular row price");grid++;}
if(3n*30n>94n||94n>96n||99n*83n<=8200n||4n*33n*12n*8200n!==99n*3200n*41n)throw Error("resource or atom coefficient");return{rationalPrices:grid,highPrice:"30/alpha",lowPrice:"8/alpha+20/3",uniformCoefficient:"32/alpha",rowMargin:"33/100",sixMarkAtomLower:"99/8200 > 1/83"};}
console.log(JSON.stringify(check(),null,2));
