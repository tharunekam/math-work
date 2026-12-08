function optimalRelativeGap(E){
 const f=[0n,1n];while(f.length<3*E+10)f.push(f.at(-1)+f.at(-2));const map=new Map;
 for(let i=2;i<=E;i++)for(let j=2;2*j<=E;j++)if((f[i]|f[j])&1n){const u=f[i]+f[j]**2n;if(!map.has(u))map.set(u,[i,j])}
 const vs=[...map.keys()].sort((a,b)=>a<b?-1:a>b?1:0),M=vs.at(-1)-vs[0],axis=new Set;for(let i=3;f[i]-f[i-1]<=M;i++)for(let j=2;j<i;j++){const d=f[i]-f[j];if(d<=M)axis.add(d)}for(let i=3;f[i]**2n-f[i-1]**2n<=M;i++)for(let j=2;j<i;j++){const d=f[i]**2n-f[j]**2n;if(d<=M)axis.add(d)}
 let best=[null,null],bad=[[],[]],tested=[0,0],present=[0,0];
 for(let j=1;j<vs.length;j++){const y=vs[j],got=[false,false];for(let i=j-1;i>=0&&!(got[0]&&got[1]);i--){const x=vs[i],d=y-x,par=Number(d%2n);if(got[par])continue;tested[par]++;if(axis.has(d))continue;got[par]=true;present[par]++;
 let h=[String(y),String(d),map.get(y),map.get(x)];if(y*y-25n*d*y+5n*d*d>0n)bad[par].push(h);
 if(!best[par]||y*BigInt(best[par][1])>d*BigInt(best[par][0]))best[par]=h;
 }}return {E,eligible:vs.length,possible_pairs:vs.length*(vs.length-1)/2,axes:axis.size,closest_found:present,axis_membership_tests:tested,best,fail_counts:bad.map(s=>s.length),examples:bad.map(s=>s.slice(0,5)),exit:0};
}
function secondRelativeReplay(E){
 const f=[0n,1n];while(f.length<3*E+16)f.push(f.at(-1)+f.at(-2));const F=new Set(f.slice(2)),ss=f.map(x=>x*x),Sq=new Set(ss.slice(2)),vals=new Set;
 for(let j=2;2*j<=E;j++)for(let i=2;i<=E;i++)if(f[i]%2n||f[j]%2n)vals.add(ss[j]+f[i]);let all=[...vals].sort((a,b)=>a<b?-1:1),lo=0,far=0,close=0,checked=[0,0],axisCount=0;
 function possible(v,z,any){let l=2,r=v.length;while(l<r){let m=(l+r)>>1;if(v[m]>z)r=m;else l=m+1}if(any.has(v[l]-z))return true;return v===f&&any.has(v[l+1]-z)}
 for(let j=1;j<all.length;j++){let y=all[j];while(lo<j&&y<=24n*(y-all[lo]))lo++;far+=lo;for(let i=lo;i<j;i++){close++;const x=all[i],d=y-x;if(possible(f,d,F)||possible(ss,d,Sq)){axisCount++;continue}checked[Number(d%2n)]++;if((y-25n*d)*y+5n*d*d>=0n)throw Error("relative inequality failed");}}
 if(far+close!==all.length*(all.length-1)/2)throw Error("partition");return {E,distinct:all.length,pairs:far+close,eliminated_below_24:far,remaining_pairs:close,remaining_true_axes:axisCount,remaining_nonaxis_even_odd:checked,exit:0}
}
if(require.main===module){console.log(JSON.stringify([optimalRelativeGap(180),secondRelativeReplay(180)],null,2))}
