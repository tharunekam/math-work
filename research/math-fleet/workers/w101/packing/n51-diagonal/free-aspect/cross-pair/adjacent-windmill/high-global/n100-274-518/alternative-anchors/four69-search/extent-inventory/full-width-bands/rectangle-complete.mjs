export function tileRectangle(W,H,labels,fixed=[],options={}) {
 const S=Math.max(W,H),bits=Array.from({length:S+2},(_,i)=>(1n<<BigInt(i))-1n);
 const rows=Array(H).fill(0n),cols=Array(W).fill(0n),taken=new Set();
 function tz(m){if(!m)throw Error("zero trailing bits");let i=0;while(!(m&4294967295n)){m>>=32n;i+=32;}return i+31-Math.clz32(Number((m&-m)&4294967295n));}
 function apply(t){const [k,x,y,w,h]=t,m=bits[w]<<BigInt(x),v=bits[h]<<BigInt(y);for(let i=y;i<y+h;i++)rows[i]^=m;for(let i=x;i<x+w;i++)cols[i]^=v;}
 function fits(x,y,w,h){if(x<0||y<0||x+w>W||y+h>H)return false;const mask=bits[w]<<BigInt(x);for(let j=y;j<y+h;j++)if(rows[j]&mask)return false;return true;}
 if(new Set(labels).size!==labels.length||labels.reduce((a,k)=>a+k*(k+1),0)!==W*H)throw Error("distinct labels and exact area required");
 for(const t of fixed){const[k,x,y,w,h]=t;if(!t.every(Number.isInteger)||taken.has(k)||!labels.includes(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1||!fits(x,y,w,h))throw Error("invalid fixed geometry");taken.add(k);apply(t);}
 const free=labels.filter(k=>!taken.has(k)).sort((a,b)=>b-a),available=free.map(()=>true),placed=[],runMap=new Map();
 const result={nodes:0,capacity:0,width:0,dead:0,depth:0,status:"exhausted",answer:null};
 function runs(line,size){const key=(line<<10n)+BigInt(size);if(runMap.has(key))return runMap.get(key);
  const a=[];let i=0;while(i<size){const tail=line>>BigInt(i);if(tail&1n){const empty=(bits[size]^line)>>BigInt(i);i+=empty?tz(empty):size-i;}else{const w=tail?tz(tail):size-i;a.push(w);i+=w;}}
  if(runMap.size<12000)runMap.set(key,a);return a;
 }
 function axis(lines,size,reachable,area){const groups=new Map(),counts=new Int32Array(S+1);for(const line of lines)groups.set(line,(groups.get(line)??0)+1);
  for(const [line,n]of groups)for(const len of runs(line,size)){if(!(reachable&(1n<<BigInt(len)))){result.width++;return false;}counts[len]+=len*n;}
  let need=0,have=0;for(let k=S;k>0;k--){need+=area[k];have+=counts[k];if(need>have){result.capacity++;return false;}}return true;
 }
 function room(line,start,dir,size){if(dir===1){const next=line>>BigInt(start);return next?tz(next):size-start;}
  const lower=line&bits[start+1];if(!lower)return start+1;const hex=lower.toString(16);return start+1-(4*(hex.length-1)+32-Math.clz32(parseInt(hex[0],16)));}
 function corners(){const list=[];for(let y=0;y<H;y++){const line=rows[y],empty=bits[W]^line;if(!empty)continue;
  const left=empty&((line<<1n)|1n),right=empty&((line>>1n)|(1n<<BigInt(W-1)));
  for(const dy of [1,-1]){const b=y-dy,opp=b<0||b>=H?bits[W]:rows[b];if(opp===line)continue;
   for(const dx of [1,-1]){let mask=(dx===1?left:right)&opp;
    while(mask){const bit=mask&-mask;mask^=bit;const x=tz(bit),w=room(line,x,dx,W),h=room(cols[x],y,dy,H);list.push([x,y,dx,dy,w,h,Math.min(w,h)]);}
   }
  }
 }return list.sort((a,b)=>a[6]-b[6]||a[4]*a[5]-b[4]*b[5]);}
 function visit(){
  if(result.answer||result.status==="node_limit")return;if(result.nodes>=(options.cap??100000)){result.status="node_limit";return;}
  result.nodes++;result.depth=Math.max(result.depth,placed.length);
  if(placed.length===free.length){if(!rows.every(r=>r===bits[W]))throw Error("coverage");result.status="packing";result.answer=[...fixed,...placed].map(t=>t.slice());return;}
  const area=new Int32Array(S+1);let sums=1n;for(let i=0;i<free.length;i++)if(available[i]){const k=free[i];area[k]=k*(k+1);sums=(sums|(sums<<BigInt(k))|(sums<<BigInt(k+1)))&bits[S+1];}
  if(!axis(rows,W,sums,area)||!axis(cols,H,sums,area))return;
  let best=null;for(const [px,py,dx,dy,bw,bh,lim]of corners()){
   const moves=[];let enough=false;for(let i=0;i<free.length&&!enough;i++)if(available[i]&&free[i]<=lim){
    const k=free[i];for(const w of [k,k+1]){const h=2*k+1-w;if(w>bw||h>bh)continue;
     const x=dx===1?px:px-w+1,y=dy===1?py:py-h+1;if(fits(x,y,w,h)){moves.push([i,[k,x,y,w,h]]);if(best&&moves.length>=best.length){enough=true;break;}}}
   }if(enough)continue;if(!moves.length){result.dead++;return;}best=moves;
  }
  for(const [i,t] of best){available[i]=false;placed.push(t);apply(t);visit();apply(t);placed.pop();available[i]=true;if(result.status!=="exhausted")break;}
 }visit();return result;
}