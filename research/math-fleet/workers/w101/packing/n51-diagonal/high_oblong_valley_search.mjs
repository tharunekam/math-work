// Enumerate distinct consecutive-side oblongs on an integer square.
// Arguments: side, minimum label, maximum label, search budget and optional seed.
function anyOblong(side,low,high,budget,seed=0){
 let visits=0,cut=false,tight=0; const cols=new Uint16Array(side),used=new Uint8Array(high+1),trail=[];const salt=(x)=>{x=Math.imul(x^x>>>16,0x7feb352d);x=Math.imul(x^x>>>15,0x846ca68b);return (x^x>>>16)>>>0;};
 const cutArea=Math.min(2750,4*low*(low+1)/2,side*side/2),cellMasks=Array.from({length:Math.floor(cutArea)+1},()=>[]);
 function areaCases(k,a,m){cellMasks[a].push(m);for(let i=k;i<=high;i++){let next=a+i*(i+1)/2;if(next>cutArea)break;areaCases(i+1,next,m|1n<<BigInt(i-low));}}
 areaCases(low,0,0n);const labelBits=Array.from({length:high+1},(_,k)=>k>=low?1n<<BigInt(k-low):0n);let remaining=side*side/2,mask=0n;
 function narrowSegments(){let seg=[];for(let a=0;a<side;){let b=a+1,y=cols[a];while(b<side&&cols[b]===y)b++;seg.push([a,b,y]);a=b;}
 const rhs=[],tops=new Map;for(let z=0;z<seg.length;z++){let [a,b,y]=seg[z],w=b-a,h=side-y;if(!h)continue;
  if(w<2*low&&(!z||seg[z-1][2]>y)&&(z+1===seg.length||seg[z+1][2]>y)){const set=[];for(const k of [w-1,w])if(k>=low&&k<=high&&!used[k]&&y+2*k+1-w<=side)set.push(k);if(!set.length)return false;rhs.push(set);}
  if(h<2*low){if(!tops.has(h))tops.set(h,[]);tops.get(h).push([a,b]);}}
 function match(sets){sets.sort((a,b)=>a.length-b.length||a[0]-b[0]);const take=new Set;function step(i){if(i===sets.length)return true;for(let k of sets[i])if(!take.has(k)){take.add(k);if(step(i+1))return true;take.delete(k);}return false;}return step(0);}
 if(!match(rhs))return false;let vert=[];
 for(const [h,runs] of tops){let right=-1,count=0;for(const [a,b] of runs){let x=Math.max(a,right);while(x<b){right=x+h+1;x=right;count++;}}const set=[h-1,h].filter(k=>k>=low&&k<=high&&!used[k]);if(set.length<count)return false;for(let i=0;i<count;i++)vert.push(set);}return match(vert);
 }
 function dfs(){
  if(++visits>budget){cut=true;return false;}let y=side,x=0;
  for(let i=0;i<side;i++)if(cols[i]<y){y=cols[i];x=i;}
  if(y===side)return true;if(remaining<=cutArea&&!cellMasks[remaining].some(m=>(m&mask)===0n)){tight++;return false;}if(trail.length>=2&&!narrowSegments()){tight++;return false;}let ranked=null;
  for(let a=0;a<side;){let b=a+1,horizon=cols[a];while(b<side&&cols[b]===horizon)b++;if(horizon<side&&(a===0||cols[a-1]>horizon)&&(b===side||cols[b]>horizon)){
  const gap=b-a,cap=side-horizon;const branch=[];
  for(let k=low;k<=high&&k<=gap&&k<=cap;k++){if(used[k])continue;for(let d=0;d<=1;d++){let w=k+d,h=k+1-d;
   if(!trail.length&&d===0||w>gap||h>cap||gap!==w&&gap-w<low||cap!==h&&cap-h<low)continue;
   if(trail.length&&k<=trail[0][0]&&((a===0||a+w===side)&&(horizon===0||horizon+h===side)))continue;
   let score=(w===gap?8:0)+(h===cap?5:0);for(const j of [a-1,a+w])if(j>=0&&j<side&&cols[j]===horizon+h)score+=3;
   branch.push([k,w,h,score,salt(k*7919+w*31+seed*982451653+a*71+horizon*5881)]);
  }}
  if(!branch.length){tight++;return false;}if(!ranked||branch.length<ranked.length){ranked=branch;x=a;y=horizon;}}
  a=b;}if(!ranked)throw Error('nonempty skyline has no valley');
  ranked.sort((a,b)=>b[3]-a[3]||(seed? a[4]-b[4]:b[0]-a[0]));
  for(const[k,w,h]of ranked){used[k]=1;mask|=labelBits[k];remaining-=w*h/2;for(let j=x;j<x+w;j++)cols[j]+=h;trail.push([k,x,y,w,h]);
    if(dfs())return true;trail.pop();for(let j=x;j<x+w;j++)cols[j]-=h;used[k]=0;mask^=labelBits[k];remaining+=w*h/2;if(cut)return false;}
  return false;
 }const found=dfs();return {side,low,high,budget,seed,status:found?'witness':cut?'partial':'excluded',visits,tight,tiles:found?trail:[]};
}
export { anyOblong };
if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
  const args = process.argv.slice(2).map(Number);
  if (args.length < 4) throw Error("expected side low high budget [seed]");
  console.log(JSON.stringify(anyOblong(...args)));
}
