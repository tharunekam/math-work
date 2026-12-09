function mixedProfiles(endpoint,cutoff=160) {
  const f=[0n,1n];for(let i=2;i<=2*endpoint;i++)f.push(f[i-1]+f[i-2]);
  const ds=[9n,14n,17n,22n,30n,59n];for(let t=6;t<=endpoint;t++){ds.push(f[t]*f[t]+f[2*t-1]);if(t%3===1)ds.push(f[t]*f[t]+f[2*t-3]);}
  const N=ds.length, B=ds.map((_,i)=>1n<<BigInt(i)),ps=[];
  for(let p=2;p<cutoff;p++)if(ps.every(q=>p%q))ps.push(p);
  if(new Set(ds.map(String)).size!==ds.length)throw Error("repeated sample item");
  let options=[];for(let p of ps.slice(1)){let tab=new Map();for(let i=0;i<N;i++){let r=Number(ds[i]%BigInt(p));let obj=tab.get(r);if(!obj){obj={m:0n,n:0};tab.set(r,obj)}obj.m|=B[i];obj.n++;}for(let [r,v] of tab)if(v.n>=3)options.push({label:p,m:v.m,n:v.n})}
  const small=ps.map(BigInt), diff=ds.map(()=>Array(N).fill(0n));for(let i=0;i<N;i++)for(let j=0;j<i;j++){let x=ds[i]-ds[j];if(x<0n)x=-x;for(let p of small)while(x%p===0n)x/=p;diff[i][j]=diff[j][i]=x}
  function gcd(x,y){while(y){const z=x%y;x=y;y=z}return x}
  const masks=new Map();for(let i=0;i<N;i++){let div=new Set();for(let z of diff[i]){if(z<=1n)continue;let extra=[];for(let g of div){let h=gcd(z,g);if(h>1n&&!div.has(h))extra.push(h)}div.add(z);for(let h of extra)div.add(h);}
   for(let g of div){let m=0n,n=0;for(let j=0;j<N;j++)if(diff[i][j]%g===0n){m|=B[j];n++}if(n>=3)masks.set(m,n)}
  }
  let label=-1;for(const [m,n] of masks)options.push({m,n,label:label--});
  return {endpoint,cutoff,N,options:options.map(v=>({...v,m:v.m.toString(16)})),large_profiles:masks.size}
}

function project(v,remove=6){let uniq=new Map();for(let o of v.options){let m=BigInt("0x"+o.m)>>BigInt(remove),n=0;for(let x=m;x;x&=x-1n)n++;if(n<3)continue;let h=m.toString(16),id=(o.label<0?"large":String(o.label))+":"+h;if(!uniq.has(id))uniq.set(id,{...o,m:h,n})}let vals=[...uniq.values()];return {...v,N:v.N-remove,options:vals,large_profiles:vals.filter(x=>x.label<0).length}}

function mixedPossible(v,budget,nodeCap=1e7){
 const W=Math.ceil(v.N/32),mask32=0xffffffffn, data=v.options.map(o=>{let x=BigInt('0x'+o.m);const w=[];for(let j=0;j<W;j++){w.push(Number(x&mask32)|0);x>>=32n}return {label:o.label,w,n:o.n}});
 function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
 let nodes=0,cuts=0;function rec(u,n,k,opts){if(++nodes>nodeCap)throw Error("node limit");if(n<=2*k)return true;if(!k)return false;
 let live=[];for(let o of opts){let c=0;for(let j=0;j<W;j++)c+=pop(u[j]&o.w[j]);if(c>=3)live.push([o,c]);}live.sort((a,b)=>b[1]-a[1]);
 let cap=0, seen=new Set();for(const [o,c] of live)if(!seen.has(o.label)){seen.add(o.label);cap+=c;if(seen.size>=k)break}cap+=2*(k-seen.size);if(cap<n){cuts++;return false}
 for(let j=0;j<live.length;j++){const [o,c]=live[j];if(c*k<n)break;
  const later=[];for(let h=j+1;h<live.length;h++)if(live[h][0].label!==o.label)later.push(live[h][0]);
  if(rec(u.map((z,i)=>z&~o.w[i]),n-c,k-1,later))return true;}
 return false}
 const u=Array(W).fill(-1);if(v.N%32)u[W-1]=2**(v.N%32)-1;const possible=rec(u,v.N,budget,data);
 return {endpoint:v.endpoint,cutoff:v.cutoff,sample:v.N,large_profiles:v.large_profiles,options:data.length,budget,possible,nodes,capacity_cuts:cuts}
}

const r=mixedPossible(project(mixedProfiles(192,3000)),9);
if(r.possible || r.sample!==249 || r.options!==4934)throw Error("unexpected tail cover");
console.log(JSON.stringify(r,null,2));
