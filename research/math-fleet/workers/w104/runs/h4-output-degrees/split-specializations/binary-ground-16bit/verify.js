"use strict";
function primeDivisors(n){const out=[];for(let i=2;i<=n;++i){if(i*i>n){out.push(n);break;}if(n%i===0){out.push(i);do n/=i;while(n%i===0);}}return out;}
function integerGcd(a,b){return b===0?a:integerGcd(b,a%b);}
function powerInteger(a,n,mod){let r=1n,v=BigInt(a),e=BigInt(n),m=BigInt(mod);while(e>0n){if(e&1n)r=r*v%m;v=v*v%m;e>>=1n;}return Number(r);}
function high(n){return 31-Math.clz32(n);}
function rem(a,b){const db=high(b);while(a&&high(a)>=db)a^=b<<(high(a)-db);return a;}
function gcdPoly(a,b){while(b)[a,b]=[b,rem(a,b)];return a;}
function fieldArithmetic(f,m){
 const size=2**m,mask=size-1,red=new Uint32Array(size);
 for(let i=0;i<size;++i)red[i]=((i*2)&mask)^((i>>(m-1))?(f^size):0);
 function mul(a,b){let c=0;while(a){if(a&1)c^=b;b=red[b];a>>>=1;}return c;}
 function pow(a,d){let ans=1;for(let i=high(d);i>=0;--i){ans=mul(ans,ans);if(d&(1<<i))ans=mul(ans,a);}return ans;}
 let frob=2;const roots=new Map();
 for(let t=1;t<=m;++t){frob=mul(frob,frob);roots.set(t,frob);}
 if(frob!==2 || primeDivisors(m).some(p=>gcdPoly(roots.get(m/p)^2,f)!==1))throw Error("reducible field");
 return {size,pow};
}
function verify(segments,limit){
 const seen=new Set(),fields=new Map(),exponents=new Set(),counts={};
 for(let a=1;2**a+1<=limit;++a){exponents.add(2**a+1);exponents.add(2**(2*a)-2**a+1);}
 for(const csv of segments){const lines=csv.trimEnd().split("\n");
 if(lines.shift()!=="d,m,modulus,x1,x2,x3,y,order")throw Error("wrong columns");
 for(const line of lines){const rr=line.split(",").map(Number);if(rr.length!==8||rr.some(x=>!Number.isSafeInteger(x)||x<0))throw Error("bad integers");const [d,m,f,x1,x2,x3,y,o]=rr;
 if(d<3||d>limit||d%2===0||exponents.has(d)||seen.has(d)||o<1||gcdCheck(d,m,o)===false)throw Error("bad index or order "+d);
 const key=[f,m].join(":");if(!fields.has(key))fields.set(key,fieldArithmetic(f,m));const K=fields.get(key);
 const physical=[x1,x1^1,x2,x2^1,x3,x3^1];if(new Set(physical).size!==6||physical.some(x=>x<0||x>=K.size)||y>=K.size)throw Error("bad roots");
 for(const x of [x1,x2,x3]){
  if((K.pow(x,d)^K.pow(x^1,d))!==y || K.pow(x,d-1)===K.pow(x^1,d-1))throw Error("derivative mismatch "+d);
 }
 counts[m]=(counts[m]||0)+1;seen.add(d);}}
 for(let d=3;d<=limit;d+=2)if(!exponents.has(d)&&!seen.has(d))throw Error("missing "+d);
 return {limit,verified:seen.size,fields:fields.size,counts,excluded_shapes:[...exponents].filter(x=>x<=limit).sort((a,b)=>a-b)};
}
function gcdCheck(d,m,o){return integerGcd(o,m)===1 && powerInteger(2,o,d)===1 && primeDivisors(o).every(p=>powerInteger(2,o/p,d)!==1);}
if(require.main===module){const fs=require("node:fs"),path=require("node:path");const folder=process.argv[2]||__dirname;const files=fs.readdirSync(folder).filter(s=>/^anchors-[0-9]+\.csv$/.test(s)).sort();console.log(JSON.stringify(verify(files.map(s=>fs.readFileSync(path.join(folder,s),"utf8")),65535),null,2));}
