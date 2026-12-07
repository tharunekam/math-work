'use strict';
function independentJoin(receipts,n=28){
 const N=n-1,fac=[1n];for(let i=1;i<=N;i++)fac.push(fac[i-1]*BigInt(i));
 const root=new Map();let strict=0n,eq=0n,open=0n,leaves=0;
 for(const {prefix,strict:s,identity:e,open:o,leaves:k} of receipts){
  if(new Set(prefix).size!==prefix.length||prefix.some(v=>!Number.isInteger(v)||v<1||v>N))throw Error('invalid prefix');
  let node=root;for(const d of prefix){if(node.has(0))throw Error('nested earlier prefix');if(!node.has(d))node.set(d,new Map());node=node.get(d);}
  if(node.size)throw Error('duplicate or nested later prefix');node.set(0,true);
  if(BigInt(s)+BigInt(e)+BigInt(o)!==fac[N-prefix.length])throw Error('incorrect compartment total');
  if(BigInt(e)>0n&&prefix.some((d,i)=>d!==i+1))throw Error('wrong equality compartment');strict+=BigInt(s);eq+=BigInt(e);open+=BigInt(o);leaves+=k;
 }
 function coverage(node,used){if(node.has(0))return 1;let count=0;for(let d=1;d<=N;d++)if(!used.has(d)){if(!node.has(d))throw Error('missing cylinder '+[...used,d].join(','));used.add(d);count+=coverage(node.get(d),used);used.delete(d);}return count;}
 const size=coverage(root,new Set());if(size!==receipts.length||strict!==fac[N]-1n||eq!==1n||open!==0n)throw Error('wrong full-order join');
 return {n,records:size,leaves,strict:String(strict),identity:String(eq),open:String(open),total:String(fac[N])};
}
module.exports={independentJoin};