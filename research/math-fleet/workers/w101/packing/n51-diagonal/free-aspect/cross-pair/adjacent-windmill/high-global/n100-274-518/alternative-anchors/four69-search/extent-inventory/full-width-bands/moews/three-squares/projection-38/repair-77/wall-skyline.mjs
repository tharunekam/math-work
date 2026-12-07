export function wallSkyline(S,L,fixed,cap=30000){
 const pool=L.filter(k=>!fixed.some(t=>t[0]===k)).sort((a,b)=>b-a),N=pool.length,bits=pool.map((_,i)=>1n<<BigInt(i)),all=(1n<<BigInt(N))-1n,front=new Uint16Array(S),pos=fixed.map(t=>t.slice()),square=(1n<<BigInt(S+1))-1n,seen=new Set(),dpCache=new Map();
 for(let y=0;y<S;y++){const spans=fixed.filter(t=>t[2]<=y&&y<t[2]+t[4]).map(t=>[t[1],t[1]+t[3]]).sort((a,b)=>a[0]-b[0]);let end=0;for(const [l,r]of spans){if(l!==end)throw Error('input is not a left prefix');end=r;}front[y]=end;}
 const result={nodes:0,repeat:0,axis:0,forced:0,fit:0,limit:false,answer:null};let calls=0;
 function possible(mask){let val=dpCache.get(mask);if(val!==undefined)return val;val=1n;for(let i=0;i<N;i++)if(mask&bits[i]){let k=pool[i];val=(val|(val<<BigInt(k))|(val<<BigInt(k+1)))&square;}if(dpCache.size<120000)dpCache.set(mask,val);return val;}
 const has=(d,b)=>d>=0&&!!((b>>BigInt(d))&1n);
 function step(mask){
  if(result.nodes>=cap){result.limit=true;return;}result.nodes++;if(!mask){if(!front.every(v=>v===S))throw Error('wrong final front');result.answer=pos.map(t=>t.slice());return;}
  let min=S,mindim=S,maxTile=0;const used=[];for(let i=0;i<N;i++)if(mask&bits[i]){mindim=Math.min(mindim,pool[i]);maxTile=Math.max(maxTile,pool[i]);used.push(i);}
  const runs=[];for(let i=0;i<S;){let j=i+1;while(j<S&&front[j]===front[i])j++;runs.push([front[i],i,j]);min=Math.min(min,front[i]);i=j;}
  const key=mask+':'+runs.map(([x,l,r])=>x+'-'+(r-l)).join('/');if(seen.has(key)){result.repeat++;return;}if(seen.size<180000)seen.add(key);
  const sums=possible(mask),axis=new Map();for(const [x,l,r]of runs){if(!has(S-x,sums)){result.axis++;return;}axis.set(x,(axis.get(x)||0)+(r-l));}
  let height=0;for(const x of [...axis.keys()].sort((a,b)=>a-b)){height+=axis.get(x);if(x<S&&!has(height,sums)){result.axis++;return;}}
  for(const i of used){const k=pool[i];let fit=false;for(const w of [k,k+1]){let run=0;for(const[x,l,r]of runs){run=(x+w<=S)?run+r-l:0;if(run>=2*k+1-w){fit=true;break;}}if(fit)break;}if(!fit){result.fit++;return;}}
  const immutable=runs.filter(([x])=>x<S&&x<min+mindim),forced=new Set();let best=null;for(const[x,l,r]of immutable){const span=r-l,body=[],must=[];for(const i of used){const k=pool[i],others=possible(mask^bits[i]);if(!has(span,others))must.push(i);for(const h of[k,k+1]){const w=2*k+1-h;if(w+x<=S&&has(span-h,others))body.push([i,k,w,h]);}}
   if(!body.length||must.some(i=>forced.has(i))){result.forced++;return;}for(const i of must)forced.add(i);
   if(!best||body.length<best.body.length)best={x,l,r,body};}
  const{x,l,body}=best;for(const[i,k,w,h]of body){front.fill(x+w,l,l+h);pos.push([k,x,l,w,h]);step(mask^bits[i]);pos.pop();front.fill(x,l,l+h);if(result.answer||result.limit)return;}
 }
 step(all);return result;
}
