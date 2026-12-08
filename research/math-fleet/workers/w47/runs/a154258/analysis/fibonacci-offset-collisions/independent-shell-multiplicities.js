function auditExactLoss(root){
 const H=2n*BigInt(root),f=[0n,1n];while(f.at(-1)<=H)f.push(f.at(-1)+f.at(-2));
 const unique=new Map(),dups=new Map();let total=0;
 for(let t=2;f[t]**2n+1n<=H;t++)
  for(let i=2;i<f.length;i++){let x=f[i]+f[t]**2n;if(x>H)break;if(!((f[i]|f[t])&1n))continue;
   total++;const old=unique.get(x);if(old){if(dups.has(x))throw Error("three representatives");dups.set(x,[old,[i,t]]);}else unique.set(x,[i,t]);}
 const expected=new Map();
 function add(i,s,t,j){const x=f[i]+f[j]**2n;if(x>H)return;
  if(x!==f[s]+f[t]**2n)throw Error("wrong symbolic equality");
  if(((f[i]|f[j])&1n)&&((f[s]|f[t])&1n)){if(expected.has(x))throw Error("two classified collisions");expected.set(x,[[i,j],[s,t]])}}
 for(let t=4;f[t]**2n+1n<=H;t++){while(f.length<=2*t)f.push(f.at(-1)+f.at(-2));add(2*t-1,2*t-3,t,t-2);add(2*t,2*t-1,t,t-2)}
 for(const r of [[5,3,3,2],[6,5,3,2],[6,4,4,3],[7,6,4,3],[8,5,5,4]])add(...r);
 for(const [x,w] of expected){const y=dups.get(x);if(!y||JSON.stringify(y)!==JSON.stringify(w))throw Error("missing pair");}
 if(expected.size!==dups.size||expected.size!==total-unique.size)throw Error("extra pair");
 return {root:String(root),digits:String(root).length,eligible_pairs:total,distinct:unique.size,parity_loss:[0n,1n].map(k=>[...expected.keys()].filter(x=>x%2n===k).length),loss:expected.size,maximum_multiplicity:dups.size?2:1,exit:0};
}
if(typeof module!=="undefined")module.exports={auditExactLoss};
if(typeof require!=="undefined"&&require.main===module){const fs=require("node:fs");console.log(JSON.stringify(JSON.parse(fs.readFileSync(process.argv[2],"utf8")).map(r=>auditExactLoss(r.m)),null,2))}
