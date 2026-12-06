"use strict";
function balancedKernel(words,weights) {
  const lengths=words.map(x=>x.length),degree=lengths.reduce((a,n,j)=>a+(n-1)*weights[j],0);
  const bound=lengths.reduce((a,v)=>a*BigInt(v),1n);
  const digits=Math.ceil((2n*bound+2n).toString(2).length/4),base=1n<<BigInt(4*digits),half=base>>1n;
  const zero="0".repeat(digits),one="1".padStart(digits,"0");let value=1n;
  for(let i=0;i<words.length;i++){
    const w=weights[i],word=words[i],positive=Array((word.length-1)*w+1).fill(zero),negative=positive.slice();
    for(let j=0;j<word.length;j++){const k=(word.length-1-j)*w;if(word[j]===1)positive[k]=one;else if(word[j]===-1)negative[k]=one;else throw Error("invalid sign");}
    value*=BigInt("0x"+positive.join(""))-BigInt("0x"+negative.join(""));
  }
  const sign=value<0n?-1n:1n,text=(sign*value).toString(16).padStart(digits*(degree+1),"0");if(text.length!==digits*(degree+1))throw Error("Kronecker overflow");
  let carry=0n;const coefficients=[];for(let j=0;j<=degree;j++){const k=(degree-j)*digits;let x=BigInt("0x"+text.slice(k,k+digits))+carry;carry=0n;if(x>=half){x-=base;carry=1n;}coefficients.push(sign*x);}
  if(carry!==0n)throw Error("Kronecker final carry");return coefficients;
}
function integerPrefix(rows,h) {
  let a=Array(h+1).fill(0n);a[0]=1n;
  for(let w=1;w<=9;w++){let b=a.slice();for(let j=1;j*w<=h;j++){const z=rows[w-1][j-1];if(z!=="+"&&z!=="-")throw Error("invalid prefix");for(let k=j*w;k<=h;k++)b[k]+=(z==="+"?1n:-1n)*a[k-j*w];}a=b;}return a;
}
function synchronizedLift(rows,h,scale=1){
  if(!Number.isSafeInteger(scale)||scale<1)throw Error("bad scale");const M=10080*scale,K=2*M,lens=[1260,105,630,63,210,45,315,35].map(n=>scale*n);
  if(!Number.isSafeInteger(K)||h>=315*scale)throw Error("unsupported prefix length/scale");
  const check=integerPrefix(rows,h);if(check.some(v=>v < -1n||v>1n))throw Error("nonflat starting prefix");const eight=lens.map((m,j)=>{const w=j+2,z=Array(m).fill(1);
    for(let i=1;i*w<=h;i++)z[i]=rows[j+1][i-1]==="+"?1:-1;
    if(w===2){for(let i=0;i<m/2;i++)z[m-1-i]=-z[i];}
    return z;});
  const q=balancedKernel(eight,[2,3,4,5,6,7,8,9]),ss=[];let total=0n;for(let v of q)ss.push(total+=v);if(total!==0n)throw Error("unbalanced product");ss.pop();
  const D=new Uint8Array(45);D[0]=1;for(let w=2;w<=9;w++)for(let d=44;d>=w;d--)D[d]^=D[d-w];
  const support=Array.from(D,(_,i)=>i).filter(i=>D[i]),C=new Uint8Array(M-44),E=new Uint8Array(M);
  for(let j=0;j<C.length;j++){let t=0;if(j<=h){const requested=j&&rows[0][j-1]==="-"?1:0;for(const k of support)if(k&&k<=j)t^=C[j-k];t^=requested;}
    else if(!(ss[j]&1n))t=Number((ss[j]/2n)&1n);
    C[j]=t;if(!(ss[j]&1n)&&t!==Number((ss[j]/2n)&1n))throw Error("incompatible even output");}
  for(let j=0;j<C.length;j++)if(C[j])for(const k of support)E[j+k]^=1;
  const host=Array.from(E,v=>1-2*v),words=[host,...eight],weights=[1,2,3,4,5,6,7,8,9];for(let w=1;w<=9;w++){if(words[w-1][0]!==1)throw Error("wrong constant");for(let j=1;j*w<=h;j++)if(words[w-1][j]!== (rows[w-1][j-1]==="+"?1:-1))throw Error("prefix mismatch");}
  const p=balancedKernel(words,weights);if(p.length!==K-44)throw Error("wrong degree");for(let j=0;j<=h;j++)if(p[j]!==check[j])throw Error("direct prefix mismatch");let first=null,peak=0n,even=0;
  for(let j=0;j<p.length;j++){const v=p[j],abs=v<0n?-v:v;if((v&3n)===2n)throw Error("residue 2");if(!(v&1n))even++;if(abs>1n&&first===null)first=[j,v.toString()];if(abs>peak)peak=abs;}
  return{h,period:K,weighted_endpoints:words.map((z,j)=>z.length*(j+1)),block_lengths:words.map(z=>z.length),raw_block_positive_indices:words.map(z=>z.slice(1).map(v=>v===1?"+":"-").join("")),exact_coefficient_count:p.length,forbidden_residues:0,even_coefficients:even,first_failure:first,peak:peak.toString(),through_136:p.slice(0,137).map(String)};
}
if(typeof require!=="undefined"&&require.main===module){const fs=require("node:fs"),r=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),h=+(process.argv[3]||135),scale=+(process.argv[4]||Math.floor(h/315)+1);console.log(JSON.stringify(synchronizedLift(r.rows,h,scale),null,2));}
