function axisNondegenerate(E,partition=0,parts=1){
 const f=[0n,1n];while(f.length<2*E+20)f.push(f.at(-1)+f.at(-2));let rmap=new Map;
 for(let j=2;2*j<=E;j++)for(let i=2;i<=E;i++)if(f[i]%2n||f[j]%2n){let a=f[i],b=f[j]*f[j],u=a+b;if(!rmap.has(u))rmap.set(u,[]);rmap.get(u).push([a,b,i,j])}
 const xs=[...rmap.keys()].sort((a,b)=>a<b?-1:a>b?1:0),labels=xs.map(x=>rmap.get(x)),D=xs.at(-1)-xs[0],axis=new Map;
 function add(x,k){if(x<=D)axis.set(x,(axis.get(x)||0)|k)}
 for(let i=3;f[i]-f[i-1]<=D;i++)for(let j=2;j<i;j++)add(f[i]-f[j],1);
 for(let i=3;f[i]**2n-f[i-1]**2n<=D;i++)for(let j=2;j<i;j++)add(f[i]**2n-f[j]**2n,2);
 const lows=Uint32Array.from(xs,x=>Number(x&4294967295n)),mask=(1<<22)-1,bloom=new Uint8Array(mask+1);
 for(const v of axis.keys())bloom[Number(v&BigInt(mask))]=1;let seen=0,genuineAxis=0,undegen=0,counts=new Map;
 for(let j=1;j<xs.length;j++){if(j%parts!==partition)continue;const upper=xs[j],uj=lows[j];for(let i=0;i<j;i++){seen++;if(!bloom[(uj-lows[i])&mask])continue;let x=xs[i],d=upper-x,cat=axis.get(d);if(!cat)continue;genuineAxis++;let q=0;
   for(const [A,B] of labels[j])for(const [C,F]of labels[i])if(A!==C&&A!==F&&B!==C&&B!==F&&A!==x&&B!==x)q++;
   if(q){undegen++;if(!counts.has(d))counts.set(d,[0,0,cat]);const v=counts.get(d);v[0]++;v[1]+=q}
 }}
 return {E,parts,partition,shifts:xs.length,all_axis_magnitudes_within_range:axis.size,seen,genuineAxis,undegen,counts:[...counts].map(([k,z])=>[String(k),...z])};
}
function fixedAxisND(d){
 const bound=27444067*Math.abs(d),f=[0,1],m=new Map;
 while(f.at(-1)<=3*bound)f.push(f.at(-1)+f.at(-2));
 for(let i=2;f[i]<=bound;i++)for(let j=2;f[j]**2<=bound;j++)if(f[i]%2||f[j]%2){let u=f[i]+f[j]**2;if(!m.has(u))m.set(u,[]);m.get(u).push([f[i],f[j]**2])}
 const offsets=[];let labelCount=0;for(const [x,low] of m){const high=m.get(x+d);if(!high)continue;let k=0;
 for(const [c,l]of low)for(const [a,b]of high){const terms=[a,b,-c,-l];let sums=[0];for(const term of terms)sums=sums.concat(sums.map(s=>s+term));if(sums.slice(1).every(v=>v!==0))k++}
 if(k){offsets.push([x,k]);labelCount+=k}}
 return {d,distinct:offsets.length,labelled:labelCount,offsets:offsets.sort((a,b)=>a[0]-b[0])};
}
if(require.main===module){const full=axisNondegenerate(254),by={};for(const [d,u,v,k] of full.counts){const key=Number(BigInt(d)%2n)+"/"+k;let z=by[key]||=[0,0];z[0]=Math.max(z[0],u);z[1]=Math.max(z[1],v)}if(full.seen!==397070290||full.genuineAxis!==5038715||full.undegen!==229500)throw Error("full census");console.log(JSON.stringify({by,examples:[13,29,26,21,16,60,165,39,63,1160,65].map(fixedAxisND),exit:0},null,2))}
