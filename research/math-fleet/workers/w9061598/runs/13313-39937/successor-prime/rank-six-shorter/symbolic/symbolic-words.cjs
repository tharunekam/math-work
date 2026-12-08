"use strict";
function symbolicWords(rows,parts){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),M=1n<<64n,mask=M-1n,mod=M*4n,values=new Set(),fp=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n,10321n];
 for(const [i,b]of fp.entries()){let x=b%mod;const seen=new Set();for(let s=0;!seen.has(x);s++){seen.add(x);if(s>=[3,9,9][i])values.add((M-(x+3n)/4n)&mask);x=x*x%mod}if(x!==1n)throw Error("orbit")}
 const byJ=new Map(),inv=x=>{let t=1n;for(let i=0;i<6;i++)t=t*(2n-x*t)&mask;if((t*x&mask)!==1n)throw Error("nonunit product");return t},nu=q=>{let x=q+1n,k=0;while(x%2n===0n){x>>=1n;k++}return k};
 for(const j of [4n,16n,64n,256n,1024n]){const m=1024n*j,groups=new Map();for(const w of values){const l=Number(w&(m-1n));if(!groups.has(l))groups.set(l,[]);groups.get(l).push(w)}byJ.set(j,groups);}
 const report={rows:0,forms:0,fixedProducts:0,symbolicFamilies:0,lowMatches:0,boundedWords:0,progressionSurvivors:0,divisors:[],fixedWordHits:[],attaining:null,maxCap:0,byMultiplier:{}};
 for(const part of parts)for(const row of part.records){if(!row.forms.length)continue;report.rows++;
  const known=rows[row.i].map(BigInt);let tips=[31n,223n,607n];for(const q of known)tips=[...tips.filter(t=>(q+1n)%t!==0n),q];
  const sum=[3n,5n,7n,19n,31n,223n,607n,...known].reduce((a,q)=>a+nu(q),0);let products=[1n],inverses=[1n];
  for(const t of tips){const n=products.length,it=inv(t);for(let i=0;i<n;i++){products.push(products[i]*t&mask);inverses.push(inverses[i]*it&mask)}}
  report.fixedProducts+=products.length;for(const x of products)if(values.has(x))report.fixedWordHits.push({i:row.i,product:String(x)});
  for(const z of row.forms){const j=BigInt(z.j),groups=byJ.get(j);if(!groups)throw Error("unexpected multiplier");report.forms++;report.symbolicFamilies+=products.length;
   const lowK=BigInt(z.firstK),highK=BigInt(z.lastK),low=(39936n*lowK+13313n)*j-1n,hi=(39936n*highK+13313n)*j-1n,period=j*39936n,base=j*13313n-1n,binaryMask=j*1024n-1n;
   if(hi>=M||low<=0n)throw Error("unique word enclosure violated");
   const cnt=report.byMultiplier[z.j]??{forms:0,progressionSurvivors:0};cnt.forms++;report.byMultiplier[z.j]=cnt;
   const cap=sum+nu(j-1n)+6+8+3*63+424+474+1507;if(cap>report.maxCap){report.maxCap=cap;report.attaining={i:row.i,j:z.j}}
   for(let i=0;i<products.length;i++){const l=Number(products[i]*base&binaryMask);const bucket=groups.get(l);if(!bucket)continue;
    for(const w of bucket){report.lowMatches++;const q=w*inverses[i]&mask;if(q<low||q>hi)continue;report.boundedWords++;
     if((q-base)%period!==0n)continue;report.progressionSurvivors++;cnt.progressionSurvivors++;
     const r=(q+1n)/j;if(C%r===0n)report.divisors.push({row:row.i,j:z.j,tipSubset:i,r:String(r),q:String(q),word:String(w)});}
   }
  }
 }
 return report;
}
module.exports={symbolicWords};
