"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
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

const lift=function(hits,profiles,low){const bases=[[1238926361552897n,3],[93461639715357977769163558199606896584051237541638188580280321n,9]],N=1n<<128n,M=N*4n;function nu(a){if(!a)return 128;let t=0;while(!(a&1n)){a>>=1n;t++;}return t;}const orbits=bases.map(([b,start])=>{let o=[],x=b%M;for(let k=0;;k++){if(k>=start)o.push([k,(N-(x+3n)/4n)&(N-1n)]);if(x===1n)return o;x=x*x%M;}});const rows=[],max=[0,0],seen=new Set();for(const [i,idx] of hits){const v=profiles[i],ns=[...low[v.parent],v.Q];let tips=[31n,223n,607n];for(const ss of ns){const q=BigInt(ss);tips=tips.filter(t=>(q+1n)%t!==0n);tips.push(q);}let D=1n;for(const [k,t] of tips.entries())if(idx&2**k)D*=t;const diag=orbits.map(o=>{let res=0,arg=[];for(const [k,x] of o){const d=nu((D-x)&(N-1n));if(d>res){res=d;arg=[k];}else if(d===res)arg.push(k);}return [res,arg[0],arg.at(-1)];});if(Math.max(...diag.map(d=>d[0]))<64)throw Error('not a prior 64-bit hit');for(let l=0;l<2;l++)max[l]=Math.max(max[l],diag[l][0]);seen.add(String(D));rows.push({i,idx,D:String(D),diag});}return {width:128,fixedHits:hits.length,distinctD:seen.size,maximumByLayer:max,rows};};
const dir=__dirname,base=path.resolve(dir,"../../.."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8")),collect=(d,re)=>fs.readdirSync(d).filter(x=>re.test(x)).sort().flatMap(n=>read(d,n));
const low=collect(path.join(base,"input-rows"),/^rows-\d+\.json$/);
const prof=collect(dir,/^profile-\d+\.json$/);
if(process.argv[2]){const from=Number(process.argv[2]),batch=prof.slice(from,from+450).map(x=>({names:[...low[x.parent],x.Q],forms:x.forms}));assert.deepEqual(singleSymbolWords(batch),read(dir,"word-"+String(from).padStart(5,"0")+".json"));console.log("Verified affine word batch",from);}
const hits=read(dir,"word-summary.json").fixedWordHits,z=lift(hits,prof,low),s=read(dir,"sharp-word-cap.json");
assert.deepEqual(z,read(dir,"fixed-word-128.json"));
const exceptional=new Map();
for(const y of z.rows){assert.equal(y.D,prof[y.i].Q);assert(!exceptional.has(y.i));exceptional.set(y.i,Math.max(...y.diag.map(x=>x[0])));}
function valuation(a){let v=0;while(!(a&1n)){a>>=1n;v++;}return v;}
let cap=0;
for(const [i,p] of prof.entries()){const weight=[3n,5n,7n,19n,31n,223n,607n,...low[p.parent].map(BigInt),BigInt(p.Q)].reduce((a,v)=>a+valuation(v+1n),0);for(const h of p.forms)cap=Math.max(cap,weight+valuation(BigInt(h.j))+5+9+63+(exceptional.get(i)??63)+438+490+1508);}
assert.equal(cap,s.largestCorrectedCap);assert.equal(cap-1508-438+2278,s.twoCSiblingBound);console.log("Verified",z.fixedHits,"lifted fixed words, ordinary cap",cap,"two-C-sibling bound",s.twoCSiblingBound);
