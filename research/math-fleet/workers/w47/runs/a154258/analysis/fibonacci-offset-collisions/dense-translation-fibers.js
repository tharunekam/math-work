function translateCensus(D){
 if(!Number.isInteger(D)||D<16||D>1000000)throw Error('limit 16..1000000');
 const bound=27444067*D;
 const f=[0,1];while(f.at(-1)<=bound)f.push(f.at(-1)+f.at(-2));
 const axis=new Uint8Array(D+1),kinds={};
 for(let i=3;i<f.length&&f[i]-f[i-1]<=D;i++)for(let s=2;s<i;s++){let d=f[i]-f[s];if(d<=D)axis[d]|=1}
 for(let t=3;f[t]**2-f[t-1]**2<=D;t++)for(let j=2;j<t;j++){let d=f[t]**2-f[j]**2;if(d<=D)axis[d]|=2}
 const shifts=new Set();
 for(let i=2;f[i]<=bound;i++)for(let j=2;f[j]**2<=bound;j++)if((f[i]%2)||(f[j]%2))shifts.add(f[i]+f[j]**2);
 const values=[...shifts].sort((a,b)=>a-b),counts=new Uint32Array(D+1),hits=new Map();
 for(let b=0;b<values.length;b++)for(let a=b-1;a>=0;a--){const d=values[b]-values[a];if(d>D)break;if(!axis[d])counts[d]++;}
 const hist={},top=[];let max=0,finite=0,infinite=0,ev=0,odd=0;
 for(let d=1;d<=D;d++){if(axis[d]){infinite++;kinds[axis[d]]=(kinds[axis[d]]||0)+1;continue}
 const k=counts[d];hist[k]=(hist[k]||0)+1;finite++;if(k){if(d%2)odd++;else ev++;}
 if(k>max){max=k;top.length=0;}if(k===max)top.push(d);}
 for(const d of top){const s=[];for(let a of values)if(shifts.has(a+d))s.push(a);if(s.length!==max)throw Error('max witness');hits.set(d,s)}
 return {D,uniform_index_cutoff_value:bound,bounded_shift_values:values.length,number_infinite:infinite,infinite_types:kinds,number_finite:finite,nonaxis_positive_cardinality_by_parity:[ev,odd],exact_finite_histogram:hist,maximum_finite_intersection:max,maximizers:Object.fromEntries(hits),exit:0};
}
if(typeof module!=="undefined")module.exports={translateCensus};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(translateCensus(Number(process.argv[2]||1000000)),null,2));