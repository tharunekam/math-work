"use strict";const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function pairedWords(names,rows){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),N=1n<<64n,mask=N-1n,lo32=(1n<<32n)-1n;
 const words=new Set(),bases=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];for(const [i,v] of bases.entries()){let q=v%(4n*N);for(let j=0;;j++){if(j>=[3,9][i])words.add((N-(q+3n)/4n)&mask);if(q===1n)break;q=q*q%(4n*N);}}
 function nu(x){if(x===0n)throw Error("zero coefficient");let a=0;while(!(x&1n)){a++;x>>=1n;}return a;}
 function inv(a){let v=1n;for(let j=0;j<6;j++)v=v*(2n-a*v)&mask;if((a*v&mask)!==1n)throw Error("nonunit");return v;}
 let tips=[31n,223n,607n];for(const z of names){const p=BigInt(z);tips=tips.filter(x=>(p+1n)%x!==0n);tips.push(p);}
 const P=[1n],I=[1n];for(const t of tips){const n=P.length,u=inv(t);for(let k=0;k<n;k++){P.push(P[k]*t&mask);I.push(I[k]*u&mask);}}
 const low=Uint32Array.from(P,v=>Number(v&lo32)),fixedHits=[];for(let i=0;i<P.length;i++)if(words.has(P[i]))fixedHits.push([i,String(P[i])]);const wt=[3n,5n,7n,19n,31n,223n,607n,...names.map(BigInt)].reduce((s,x)=>s+nu(x+1n),0);
 const memo=new Map(),buckets=new Map(),divs=new Map(),out={rows:rows.length,tipSubsets:P.length,fixedHits,wordTests:0,congruences:0,divisions:0,newDivisions:0,maximumCap:0,divisors:[]};
 function solutions(a,b,c){const tag=[a,b,c].join('/');if(memo.has(tag))return memo.get(tag);const t=nu(b),unit=1n<<BigInt(t),P0=N/unit,B=b/unit,D=c/unit;
  if(c%(2n*unit)!==0n||t>53)throw Error('uncertified derivative');const small=unit-1n,m=Number(small),rem=P0-1n,bInv=inv(B),a32=Number(a&lo32);
  if(!buckets.has(t)){const dict=new Map();for(const w of words){const z=Number(w&small);if(!dict.has(z))dict.set(z,[]);dict.get(z).push(w);}buckets.set(t,dict);}
  const bucket=buckets.get(t),roots=[];for(let i=0;i<low.length;i++){const key=t<=31?((Math.imul(low[i],a32)&m)>>>0):Number(P[i]*a&small);const choices=bucket.get(key);if(!choices)continue;
   for(const w of choices){const val=(I[i]*w-a)&mask;if(val%unit)throw Error('failed lift compatibility');const e=val/unit;let r=e*bInv&rem;if(D){let count=0;for(;;){const s=(e-D*r*r)*bInv&rem;if(s===r)break;r=s;if(++count>64)throw Error('Hensel contraction');}}
    if(((a+b*r+c*r*r)*P[i]&mask)!==w)throw Error('invalid exact root');roots.push(r);}
  }const result={period:P0,roots};memo.set(tag,result);return result;}
 for(const row of rows){const j=BigInt(row.j),m=BigInt(row.kind==='sibling'?row.j2:row.d),A=j*13313n-1n,B=j*39936n,E=row.kind==='sibling'?m*13313n-1n:m*A-1n,F=row.kind==='sibling'?m*39936n:m*B;
  const lo=BigInt(row.firstK),hi=BigInt(row.lastK);out.maximumCap=Math.max(out.maximumCap,wt+nu(j)+nu(m)+5+9+2*63+438+490+1508);
  for(const [a,b,c] of [[A,B,0n],[E,F,0n],[A*E,A*F+B*E,B*F]]){const {period,roots}=solutions(a,b,c);out.wordTests+=P.length;out.congruences+=roots.length;for(let k of roots){if(k<lo)k+=((lo-k+period-1n)/period)*period;for(;k<=hi;k+=period){out.divisions++;const key=String(k);if(!divs.has(key)){const r=13313n+39936n*k;divs.set(key,C%r===0n);out.newDivisions++;}if(divs.get(key))out.divisors.push({row,k:key});}}}
 }return out;
}
const dir=__dirname,{inputs}=require("../../../finite-replay.cjs"),read=f=>JSON.parse(fs.readFileSync(path.join(dir,f))),data=fs.readdirSync(dir).filter(x=>/^profiles-\d+\.json$/.test(x)).sort().flatMap(read);if(require.main===module){const z=read(process.argv[2]);for(const rec of z.rows){const x=data[rec.i];assert.deepEqual(pairedWords(inputs[x.parent].row,x.options),rec.out);}console.log("Verified",z.start,z.rows.length);}module.exports={pairedWords};
