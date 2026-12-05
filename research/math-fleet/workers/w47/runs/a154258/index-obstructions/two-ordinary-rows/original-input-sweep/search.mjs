import {openSync,writeSync,closeSync} from 'node:fs';
function screening(residue,modulus,first,count,onWitness){
 const a=BigInt(residue),M=BigInt(modulus),lo=a+BigInt(first)*M,hi=lo+BigInt(count-1)*M;
 const F=[0n,1n];while(F.at(-1)<=hi)F.push(F.at(-1)+F.at(-2));
 const gcd=(x,y)=>{while(y){let r=x%y;x=y;y=r}return x};
 const bases=[2n,3n,5n],small=[];for(let j=3;j<200;j+=2)if(small.every(p=>j%p!==0))small.push(j);
 const indices=[];for(let s=2;F[s]<hi;s++)for(let t=2;t<F.length&&F[s]+F[t]**2n<hi;t++){const h=F[s]+F[t]**2n;if(Number((a+h)%2n)!==1||!((F[s]|F[t])&1n))continue;if(gcd((a-h%M+M)%M,M)===1n)indices.push([s,t,h]);}
 function probable(x){if(x<3n)return false;for(const p of small)if(x%BigInt(p)===0n)return x===BigInt(p);let d=x-1n,k=0;while(!(d&1n)){d/=2n;k++}for(let base of bases){let r=1n,b=base,e=d;while(e){if(e&1n)r=r*b%x;b=b*b%x;e>>=1n}if(r===1n||r===x-1n)continue;let yes=false;for(let j=1;j<k;j++){r=r*r%x;if(r===x-1n){yes=true;break}}if(!yes)return false}return true;}
 const missing=[],records=[];let max=0,final=null;for(let i=0,n=lo;i<count;++i,n+=M){let found=null,j=0;for(const [s,t,h]of indices){j++;if(h<n&&probable(n-h)){found={index:i+first,n:String(n),s,t,p:String(n-h),trials:j};break}}if(found)onWitness(found);if(!found)missing.push(String(n));else if(found.s>max){max=found.s;records.push(found)}else if(found.s===max&&found.trials>(final?.trials??0))final=found;}
 return {a:residue,M:modulus,first,count,catalog:indices.length,records,tie:final,no_probable_witness:missing};
}
const first=Number(process.argv[2]),count=Number(process.argv[3]),file=process.argv[4];
if(!Number.isSafeInteger(first)||first<0||!Number.isSafeInteger(count)||count<1||!file)throw Error("expected first index, positive count and output filename");
const fd=openSync(file,'w');let buffer='';
try {
 const result=screening("3109993802059079597369987","5246726770511988169187010",first,count,({index,n,s,t,p})=>{buffer += [index,n,s,t,p].join(" ")+"\n";if(buffer.length>262144){writeSync(fd,buffer);buffer=''}});
 if(buffer)writeSync(fd,buffer);
 if(result.no_probable_witness.length){console.error(JSON.stringify(result.no_probable_witness));throw Error("unresolved inputs: inspect candidates individually")}
 console.log(JSON.stringify(result));
} finally {closeSync(fd)}
