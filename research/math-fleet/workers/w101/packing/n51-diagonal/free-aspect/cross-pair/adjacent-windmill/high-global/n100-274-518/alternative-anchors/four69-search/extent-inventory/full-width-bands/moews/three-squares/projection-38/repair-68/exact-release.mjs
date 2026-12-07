function corridorCuts(S,placements,missing) {
 const labels=[...placements.map(p=>p[0]),missing].sort((a,b)=>a-b),cuts=new Map(),bad=[];
 function impossible(g,h,excluded){
  if(g<=0||h<=0)return null;
  const items=labels.filter(k=>k<=g&&!excluded.includes(k)), n=items.length, all=(1n<<BigInt(g+1))-1n,target=1n<<BigInt(g);
  function step(pop,k){return (pop|(pop<<BigInt(k))|(pop<<BigInt(k+1)))&all;}
  const pre=[1n],suf=[...Array(n+1)].fill(1n);for(let i=0;i<n;i++)pre.push(step(pre[i],items[i]));for(let i=n-1;i>=0;i--)suf[i]=step(suf[i+1],items[i]);
  if(!(pre[n]&target))return "width";let cap=0;
  for(let i=0;i<n;i++){const k=items[i],a=pre[i],b=suf[i+1];function sum(v){for(let j=0;j<=v;j++)if(((a>>BigInt(j))&1n)&&((b>>BigInt(v-j))&1n))return true;return false;}
   const viable=[k,k+1].filter(w=>w<=g&&sum(g-w));if(!viable.length)continue;const reach=Math.max(...viable.map(w=>2*k+1-w));if(reach<h&&!sum(g))return "required-span";
   cap+=Math.max(...viable.map(w=>w*Math.min(h,2*k+1-w)));}
  return cap<g*h?"area":null;}
 function emit(i,j,sign,g,h){const excluded=[i,j].filter(x=>x>=0).map(i=>placements[i][0]),reason=impossible(g,h,excluded);if(!reason)return;const mask=[i,j].filter(x=>x>=0).reduce((m,i)=>m|(1n<<BigInt(i)),0n);if(!cuts.has(String(mask)))cuts.set(String(mask),[i,j,sign,g,h,reason]);}
 for(const ax of[1,2]){const bx=3-ax;for(let i=0;i<placements.length;i++){const a=placements[i];emit(i,-1,ax,a[ax],a[bx+2]);emit(i,-1,-ax,S-a[ax]-a[ax+2],a[bx+2]);
  for(let j=0;j<placements.length;j++)if(i!==j){const b=placements[j];const h=Math.min(a[bx]+a[bx+2],b[bx]+b[bx+2])-Math.max(a[bx],b[bx]);if(h>0)emit(i,j,ax,b[ax]-a[ax]-a[ax+2],h);}}}
 return {cuts:[...cuts.keys()].map(BigInt),reasons:[...cuts.values()]};}
function releaseSets(n,cuts,budget,visit) {
 const positions=Array.from({length:n},(_,i)=>1n<<BigInt(i)),all=(1n<<BigInt(n))-1n, out={calls:0,covers:0,matchingPrunes:0};
 const pop=m=>{let n=0;while(m){m&=m-1n;n++;}return n;};
 function rec(take,ban,remaining,target){
  out.calls++;if(target<0)return;let todo=[],forced=0n;for(const c of remaining){if(c&take)continue;const d=c&~ban;if(!d)return;if(!(d&(d-1n)))forced|=d;else todo.push(d);}
  if(forced){let p=pop(forced);if(p>target)return;rec(take|forced,ban,todo,target-p);return;}
  if(!todo.length){const pool=positions.filter(bit=>!(bit&(take|ban)));function fill(i,a,k){if(!k){out.covers++;visit(a);return;}for(let j=i;j<=pool.length-k;j++)fill(j+1,a|pool[j],k-1);}if(pool.length>=target)fill(0,take,target);return;}
  if(!target)return;
  let used=0n,pairs=0;for(const d of todo)if(!(d&used)){used|=d;if(++pairs>target){out.matchingPrunes++;return;}}
  const counts=new Map();for(const c of todo)for(let d=c;d;d&=d-1n){const b=d&-d;counts.set(b,(counts.get(b)||0)+1);}let best=0n,score=-1;for(const [b,c]of counts)if(c>score){best=b;score=c;}
  rec(take|best,ban,todo,target-1);rec(take,ban|best,todo,target);}
 rec(0n,0n,cuts,budget);return out;}
function perimeterCompletion(S,initial,inventory,cap=2000,allowed=null) {
 const pos=initial.map(t=>t.slice()),pool=inventory.slice().sort((a,b)=>b-a),out={nodes:0,parity:0,strip:0,capacity:0,corner:0,limit:false,answer:null};
 function check(){if(out.nodes>=cap){out.limit=true;return;}out.nodes++;if(!pool.length){out.answer=pos.map(t=>t.slice());return;}
  let Xcharge=0,Ycharge=0;for(const[k,x,y,w,h] of pos){if(w%2)Xcharge+=(x%2?-h:h);if(h%2)Ycharge+=(y%2?-w:w);}
  let signed=1n,weight=0,edges=1n;for(const k of pool){const e=k+(k%2);weight+=e;signed|=signed<<BigInt(e);edges|=(edges<<BigInt(k))|(edges<<BigInt(k+1));}
  function attainable(v){const d=weight+v;return d>=0&&d%2===0&&!!(signed>>BigInt(d/2)&1n);}
  if(!attainable(-Xcharge-Ycharge)||!attainable(-Xcharge+Ycharge)){out.parity++;return;}
  const xs=[...new Set([0,S,...pos.flatMap(q=>[q[1],q[1]+q[3]])])].sort((a,b)=>a-b),ys=[...new Set([0,S,...pos.flatMap(q=>[q[2],q[2]+q[4]])])].sort((a,b)=>a-b);
  const W=xs.length-1,H=ys.length-1,grid=new Uint8Array(W*H);for(const[,x,y,w,h]of pos){const a=xs.indexOf(x),b=xs.indexOf(x+w),c=ys.indexOf(y),d=ys.indexOf(y+h);for(let j=c;j<d;j++)grid.fill(1,j*W+a,j*W+b);}
  function axis(horizontal){const Nx=horizontal?W:H,Ny=horizontal?H:W,X=horizontal?xs:ys,Y=horizontal?ys:xs,spaces=new Int32Array(S+1);
   for(let j=0;j<Ny;j++){let open=-1;for(let i=0;i<=Nx;i++){const used=i===Nx||grid[horizontal?j*W+i:i*W+j];if(!used&&open<0)open=i;if(used&&open>=0){const d=X[i]-X[open];if(!(edges>>BigInt(d)&1n)){out.strip++;return false;}spaces[d]+=d*(Y[j+1]-Y[j]);open=-1;}}}
   let cells=0,needed=0,prev=S+1;for(const k of pool){for(let d=prev-1;d>=k;d--)cells+=spaces[d];needed+=k*(k+1);if(needed>cells){out.capacity++;return false;}prev=k;}return true;}
  if(!axis(true)||!axis(false))return;
  let choices=null;for(let j=0;j<H;j++)for(let i=0;i<W;i++)if(!grid[j*W+i])for(const dx of [1,-1]){
   if(dx===1?(i&& !grid[j*W+i-1]):(i+1<W&&!grid[j*W+i+1]))continue;
   for(const dy of [1,-1]){if(dy===1?(j&&!grid[(j-1)*W+i]):(j+1<H&&!grid[(j+1)*W+i]))continue;
    const px=xs[i+(dx===-1)],py=ys[j+(dy===-1)],moves=[];let beaten=false;
    for(let idx=0;idx<pool.length;idx++){const k=pool[idx];for(const w of [k,k+1]){const h=2*k+1-w,x=dx===1?px:px-w,y=dy===1?py:py-h;
     if(x<0||y<0||x+w>S||y+h>S)continue;if(allowed&&!allowed(k,x,y,w,h))continue;if(pos.some(([,X,Y,A,B])=>x<X+A&&X<x+w&&y<Y+B&&Y<y+h))continue;
     moves.push([idx,[k,x,y,w,h]]);if(choices&&moves.length>=choices.length){beaten=true;break;}}if(beaten)break;}
    if(beaten)continue;if(!moves.length){out.corner++;return;}choices=moves;
   }}
  if(!choices)throw Error('empty corner domain');for(const[idx,box]of choices){const k=pool[idx];pool.splice(idx,1);pos.push(box);check();pos.pop();pool.splice(idx,0,k);if(out.limit||out.answer)return;}
 }
 const keys=new Set(pos.map(t=>t[0]).concat(pool));if(keys.size!==pos.length+pool.length||[...keys].reduce((s,k)=>s+k*(k+1),0)!==S*S)throw Error("inventory area");check();return out;
}


export {corridorCuts,releaseSets,perimeterCompletion};
