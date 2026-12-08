"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const dir=__dirname,root=path.resolve(dir,".."),{inputs}=require("../../finite-replay.cjs");
function singleSymbolWords(rows){
 const N=1n<<64n,mask=N-1n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),bases=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n];
 const words=new Set();for(const [i,b] of bases.entries()){let x=b%(4n*N);for(let k=0;;k++){if(k>=[3,9][i])words.add((N-(x+3n)/4n)&mask);if(x===1n)break;x=x*x%(4n*N);}}
 const nu=x=>{let n=0;while((x&1n)===0n){x>>=1n;n++;}return n;};
 const inv=x=>{let t=1n;for(let k=0;k<6;k++)t=t*(2n-x*t)&mask;if((x*t&mask)!==1n)throw Error('unit inverse');return t;};const buckets=new Map();
 function bucket(J){if(buckets.has(J))return buckets.get(J);const e=nu(J)+10,g=1n<<BigInt(e),m=g-1n,P=N/g,delta=39936n*J,jinv=inv(delta/g),lookup=new Map();
  for(const w of words){const c=Number(w&m);if(!lookup.has(c))lookup.set(c,[]);lookup.get(c).push(w);}const v={g,m,P,jinv,lookup};buckets.set(J,v);return v;}
 const out={rows:rows.length,forms:0,subsets:0,lowBitMatches:0,progressionTests:0,fixedWordHits:[],divisors:[],maximumCap:0,attaining:null};
 for(const [i,{names,forms}] of rows.entries()){const ns=names.map(BigInt);let tips=[31n,223n,607n];for(const q of ns){tips=tips.filter(t=>(q+1n)%t!==0n);tips.push(q);}
  const weight=[3n,5n,7n,19n,31n,223n,607n,...ns].reduce((s,v)=>s+nu(v+1n),0),sub=[1n],iv=[];
  for(const t of tips){const n=sub.length;for(let k=0;k<n;k++)sub.push(sub[k]*t&mask);}
  for(const [k,v] of sub.entries())if(words.has(v))out.fixedWordHits.push([i,k]);
  for(const h of forms){const J=BigInt(h.j),lo=BigInt(h.firstK),hi=BigInt(h.lastK),{g,m,P,jinv,lookup}=bucket(J),offset=J*13313n-1n;
   const cap=weight+nu(J)+5+9+2*63+438+490+1508;if(cap>out.maximumCap){out.maximumCap=cap;out.attaining=[i,h.j];}out.forms++;out.subsets+=sub.length;
   for(const [k,v] of sub.entries()){const ws=lookup.get(Number(offset*v&m));if(!ws)continue;const vi=iv[k]??(iv[k]=inv(v));
    for(const w of ws){out.lowBitMatches++;const d=((w*vi-offset)&mask);if(d%g)throw Error('bad bucket');const residue=d/g*jinv&(P-1n);
     let n=residue;if(n<lo)n+=((lo-n+P-1n)/P)*P;
     for(;n<=hi;n+=P){const r=13313n+39936n*n,q=J*r-1n;if((v*q&mask)!==w)throw Error('word mismatch');out.progressionTests++;if(C%r===0n)out.divisors.push({i,k,j:h.j,r:String(r),q:String(q)});}
    }
   }
  }
 }return out;
}
const rows=[];for(const f of fs.readdirSync(root).filter(x=>/^range-\\d+\\.json$/.test(x)).sort()){const z=JSON.parse(fs.readFileSync(path.join(root,f),"utf8"));for(const e of z.records){if(e.forms?.length)rows.push({names:[...inputs[e.parent].row,e.q],forms:e.forms});}}
if(require.main===module){const i=Number(process.argv[2]||0),f="word-"+String(i).padStart(5,"0")+".json",want=JSON.parse(fs.readFileSync(path.join(dir,f),"utf8"));assert.deepEqual(singleSymbolWords(rows.slice(i,i+want.rows)),want);console.log("Verified",i,want.rows);}
module.exports={singleSymbolWords,rows};
