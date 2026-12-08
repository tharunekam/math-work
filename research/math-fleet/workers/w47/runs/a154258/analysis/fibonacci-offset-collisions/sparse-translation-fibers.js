function exactSparseTranslations(maxD){
 const D=BigInt(maxD),bound=27444067n*D;
 const f=[0n,1n];while(f.at(-1)<=bound)f.push(f.at(-1)+f.at(-2));
 const axes=new Map(),set=(d,k)=>axes.set(d,(axes.get(d)||0)|k);
 for(let i=3;f[i]-f[i-1]<=D;i++)for(let s=2;s<i;s++){const d=f[i]-f[s];if(d<=D)set(d,1)}
 for(let t=3;f[t]**2n-f[t-1]**2n<=D;t++)for(let j=2;j<t;j++){const d=f[t]**2n-f[j]**2n;if(d<=D)set(d,2)}
 const values=new Set();
 for(let j=2;f[j]**2n<=bound;j++)for(let i=2;f[i]<=bound;i++)if((f[i]|f[j])&1n)values.add(f[i]+f[j]**2n);
 const sorted=[...values].sort((a,b)=>a<b?-1:1),fiber=new Map();
 for(let i=1;i<sorted.length;i++)for(let j=i-1;j>=0;j--){const d=sorted[i]-sorted[j];if(d>D)break;
  if(!axes.has(d))fiber.set(d,(fiber.get(d)||0)+1);}
 const make=()=>({axes:{},hist:{},max:0,at:[]}),result=[make(),make()];
 for(const [d,k] of axes){const a=result[Number(d%2n)].axes;a[k]=(a[k]||0)+1;}
 for(const [d,k] of fiber){const a=result[Number(d%2n)];a.hist[k]=(a.hist[k]||0)+1;if(k>a.max){a.max=k;a.at=[]}if(k===a.max)a.at.push(String(d));}
 for(let j=0;j<2;j++){const a=result[j],universe=(D+BigInt(j))/2n;
  a.hist[0]=String(universe-BigInt(Object.values(a.axes).reduce((x,y)=>x+y,0)+Object.values(a.hist).reduce((x,y)=>x+y,0)));
  a.at.sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);
  a.smallest_maximizing_fiber=[...values].filter(x=>values.has(x+BigInt(a.at[0]))).sort((x,y)=>x<y?-1:1).map(String);
  if(a.smallest_maximizing_fiber.length!==a.max)throw Error('fiber mismatch');
 }
 return {D:String(D),height_bound:String(bound),bounded_distinct_shift_values:values.size,distinct_nonaxis_d: fiber.size,even:result[0],odd:result[1],exit:0};
}
if(typeof module!=="undefined")module.exports={exactSparseTranslations};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(exactSparseTranslations(process.argv[2]||1000000),null,2));