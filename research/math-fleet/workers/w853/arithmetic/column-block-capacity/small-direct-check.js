"use strict";
const {certify,columnWeights}=require("./four-block-certificate");
function permanent(f){
 const n=f.length,m=1<<n,D=Array(m).fill(0n);D[0]=1n;
 for(let mask=0;mask<m-1;mask++){let row=0;for(let v=mask;v;v&=v-1)row++;
 for(let j=0;j<n;j++)if(!(mask&(1<<j)))D[mask|(1<<j)]+=D[mask]*BigInt(f[Math.abs(row-j)]);}
 return D[m-1];
}
function test(){let examples=0,usable=0,strict=0,min=null;
 for(let n=4;n<=10;n++){
 const id=Array.from({length:n},(_,i)=>i),natural=permanent(id);
 const h=Math.floor(n/4),g=[h,h,h,n-3*h];
 for(let i=1;i<n;i++)for(let j=i;j<n;j++){let f=id.slice();[f[i],f[j]]=[f[j],f[i]];let r=certify(f,columnWeights(f),g,natural);examples++;
 if(r.lowerBillionths!==undefined){usable++;const actual=permanent(f);
 if(BigInt(r.lowerBillionths)*natural>actual*1000000000n)throw Error("certificate exceeds exact permanent");
 if(r.status==="strict"){strict++;if(actual<=natural)throw Error("false strict improvement");}
 const gap=(actual*1000000000n/natural)-BigInt(r.lowerBillionths);if(min===null||gap<min)min=gap;
 }}
 }
 return {examples,usable,strict,smallestVerifiedSlackBillionths:String(min)};
}
module.exports={test};if(require.main===module)console.log(JSON.stringify(test(),null,2));