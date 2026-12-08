"use strict";
function parseExact(s){return JSON.parse(s.replace(/("(?:\\.|[^"\\])*")|(-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)/g,(m,quoted,n)=>quoted||JSON.stringify(n)));}
function certifyLucas(leaf,rows){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function pow(a,k,n){let b=1n;while(k){if(k&1n)b=b*a%n;a=a*a%n;k>>=1n;}return b;}
 const proven=new Set();
 function check(n){if(n<2n||n>=2n**64n)throw Error("leaf outside exact Lucas range");
 if(proven.has(String(n)))return;
 if(n!==2n){const data=rows[String(n)],seen=new Set();let product=1n;if(!Array.isArray(data))throw Error("missing Lucas leaf");
  for(const [raw,e0,a0] of data){const p=BigInt(raw),e=Number(e0),a=BigInt(a0);
    if(p<2n||p>=n||seen.has(raw)||!Number.isInteger(e)||e<1||e>64||a<=1n||a>=n)throw Error("bad Lucas factor");
    seen.add(raw);check(p);product*=p**BigInt(e);
    if(pow(a,n-1n,n)!==1n||gcd(pow(a,(n-1n)/p,n)-1n,n)!==1n)throw Error("bad modular order");
  }if(product!==n-1n)throw Error("bad full Lucas factorization");}
 proven.add(String(n));}
 check(BigInt(leaf));return proven.size;
}
function auditNative(cert,verifyCurveChain){
 const leaves=certifyLucas(cert.leaf,cert.lucas);
 const z=verifyCurveChain(cert.links,cert.leaf,{done:[cert.leaf]},{verifyPocklington:()=>leaves});
 if(z.root!==cert.prime)throw Error("root chain mismatch");
 return {...z,lucas_nodes:leaves};
}
if(typeof module!=="undefined")module.exports={parseExact,certifyLucas,auditNative};
