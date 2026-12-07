import fs from 'node:fs';

const areaInventories = ()=>{const A=Array.from({length:25},(_,i)=>(i+4)*(i+5)),F=(1<<25)-1,result=Array.from({length:46},()=>[]),c={squareAreas:0,dimensionFits:0};let m=0,a=0;for(let i=1;i<=F;i++){let b=i&-i,k=31-Math.clz32(b);m^=b;a+=(m&b?1:-1)*A[k];if(a%90||a>4050)continue;const w=a/90;if(w===45&&m>(F^m))continue;c.squareAreas++;if(31-Math.clz32(m)+4>w)continue;c.dimensionFits++;result[w].push(m);}return {lists:result,counts:c};};
const checkBands = (ranges,all,run,cap=30000,complementCap=50000)=>{
const full=(1<<25)-1,areas=Array.from({length:25},(_,i)=>(i+4)*(i+5)),ks=Array.from({length:25},(_,i)=>i+4);
const charges=ks.map(k=>Math.ceil(k/2)),out=[];
function labels(m){let q=[];for(let x=m;x;x&=x-1)q.push(4+31-Math.clz32(x&-x));return q;}
for(const [w,start,end]of ranges){const result={width:w,range:[start,Math.min(end,all[w].length)],scanned:0,parityRejected:0,incompatible:0,exhausted:0,partial:[],events:0,positive:[],full:[]};let possible;
 const lim=90,mid=12,low=(1<<mid)-1,mask=(1n<<91n)-1n,memo=[new Map([[0,1n]]),new Map([[0,1n<<90n]])];
 function subset(m,rev){let v=memo[rev].get(m);if(v!==undefined)return v;let b=m&-m,i=31-Math.clz32(b)+(rev?mid:0),k=i+4,a=subset(m^b,rev);v=a|(rev?a>>BigInt(k):a<<BigInt(k));v|=rev?a>>BigInt(k+1):a<<BigInt(k+1);v&=mask;memo[rev].set(m,v);return v;}
 function can(m,q){return q>=0&&!!(subset(m&low,0)&(subset(m>>>mid,1)>>BigInt(90-q)));}
 function gate(m,W){for(let v=m;v;v&=v-1){const b=v&-v,k=4+31-Math.clz32(b),rest=m^b;const a=k<=W&&can(rest,W-k)&&can(rest,90-k-1);const b2=k+1<=W&&can(rest,W-k-1)&&can(rest,90-k);if(!a&&!b2)return false;}return true;}
 for(let i=start;i<Math.min(end,all[w].length);i++){const m=all[w][i],c=full^m,ids=labels(m);result.scanned++;const total=ids.reduce((a,k)=>a+Math.ceil(k/2),0);if((total%2)!==((w%2)*45%2)){result.parityRejected++;continue;}if(!gate(m,w)||!gate(c,90-w)){result.incompatible++;continue;}const r=run(w,90,ids.map(k=>[k,k+1]),cap);result.events+=r.nodes;
 if(r.capped){result.partial.push([i,m.toString(16),r.interrupted]);continue;}if(!r.witness){result.exhausted++;continue;}
 const rem=labels(c),q=run(90-w,90,rem.map(k=>[k,k+1]),complementCap);const left=r.witness.map(([j,...t])=>[ids[j],...t]);let row={i,mask:m.toString(16),left,other:{nodes:q.nodes,profiles:q.profiles,exhausted:!q.capped,interrupted:q.interrupted}};
 result.positive.push(row);if(q.witness){row.right=q.witness.map(([j,x,y,a,b])=>[rem[j],x+w,y,a,b]);result.full.push(row);break;}}
 out.push(result);if(result.full.length)break;}return out;};
const event = (S,Y,input,limit,firstRoot=0,lastRoot=Infinity)=>{
 const P=input.map(([w,h,...rest],index)=>[Math.min(w,h),Math.max(w,h),index]).sort((a,b)=>b[1]-a[1]||b[0]-a[0]||a[2]-b[2]), ks=P.map(t=>t[0]), hs=P.map(t=>t[1]), n=P.length; if(n>30||P.reduce((v,q)=>v+q[0]*q[1],0)!==S*Y)throw Error('inventory');
 const all=(1<<n)-1,middle=n>>1,lower=(1<<middle)-1,hi=(1n<<BigInt(S+1))-1n,levels=new Int32Array(Y+1),trace=[],heightMemo=new Map(),dead=new Set();
 let nodes=0,profiles=0,geometry=0,roots=0,last=-1,interrupted=-1,capped=false,witness=null;
 function possible(m,width,H){if(!width)return true;if(!m||width>S||H<=0)return false;H=Math.min(H,hs[0]);let memo=heightMemo.get(H);if(!memo){memo=[new Map([[0,1n]]),new Map([[0,1n<<BigInt(S)]])];heightMemo.set(H,memo);}
 function bits(word,reverse){let t=memo[reverse].get(word);if(t!==undefined)return t;const b=word&-word,i=31-Math.clz32(b)+(reverse?middle:0),k=ks[i],p=bits(word^b,reverse);t=p;if(hs[i]<=H)t|=reverse?p>>BigInt(k):p<<BigInt(k);if(k<=H)t|=reverse?p>>BigInt(hs[i]):p<<BigInt(hs[i]);t&=hi;memo[reverse].set(word,t);return t;}return !!(bits(m&lower,0)&(bits(m>>>middle,1)>>BigInt(S-width)));}
 function recover(){const surface=new Int32Array(S),result=[];
 function put(m){geometry++;if(!m){witness=result.map(z=>[...z]);return true;}let y=Y,x=0;for(let i=0;i<S;i++)if(surface[i]<y){x=i;y=surface[i];}let end=x+1;while(end<S&&surface[end]===y)end++;
 for(const[i,y0,w,h] of trace){if(y0!==y||!(m&(1<<i))||x+w>end)continue;surface.fill(y+h,x,x+w);result.push([P[i][2],x,y,w,h]);if(put(m^(1<<i)))return true;result.pop();surface.fill(y,x,x+w);}return false;}return put(all);}
 function event(y,rem){if(++nodes>limit){capped=true;return;}let next=Y,released=0,key=rem+':';for(let z=y+1;z<Y;z++){if(!levels[z])continue;next=Math.min(next,z);released+=levels[z];if(!possible(rem,released,Y-next))return;key+=String.fromCharCode(z,levels[z]);}if(next===Y){if(!rem&&levels[Y]===S){profiles++;recover();}return;}if(dead.has(key))return;let before=profiles;fill(next,levels[next],rem,0);if(!witness&&!capped&&profiles===before){if(dead.size>180000)dead.clear();dead.add(key);}}
 function fill(y,w,rem,start){if(capped||witness||roots>=lastRoot&&y===0&&w>0)return;if(!w){if(y){event(y,rem);return;}let root=roots++;if(root<firstRoot||root>=lastRoot)return;event(0,rem);if(capped)interrupted=root;else last=root;return;}const later=rem&(-1<<start);if(!possible(later,w,Y-y))return;for(let v=later;v&&!capped&&!witness;v&=v-1){const bit=v&-v,i=31-Math.clz32(bit),k=ks[i];for(let turn=0;turn<1+(ks[i]!==hs[i]);turn++){const width=turn?hs[i]:k,h=turn?k:hs[i];if(width>w||y+h>Y||(!i&&2*y+h>Y))continue;levels[y+h]+=width;trace.push([i,y,width,h]);fill(y,w-width,rem^bit,i+1);trace.pop();levels[y+h]-=width;}}}
 fill(0,S,all,0);return {S,Y,firstRoot,lastRoot:Number.isFinite(lastRoot)?lastRoot:null,nodes,profiles,geometry,roots,last,interrupted,capped,witness};
};

const initial=areaInventories(), report=[];let truncated=[];
for(let w=1;w<=45;w++){
  for(let start=0;start<initial.lists[w].length;start+=1500){
    const rows=checkBands([[w,start,start+1500]],initial.lists,event,30000,100000);
    for(const q of rows){if(q.full.length || q.positive.some(t=>!t.other.exhausted)) throw Error('uncertified complementary inventory');report.push(q);for(const [i,m,first] of q.partial)truncated.push([q.width,i,m,first]);}
  }
}
const resumed=[];for(const [w,i,m,first] of truncated){const mask=parseInt(m,16),labels=Array.from({length:25},(_,k)=>k+4).filter(k=>(mask>>(k-4))&1);const q=event(w,90,labels.map(k=>[k,k+1]),4000000,first);if(q.capped||q.witness) throw Error('expected exhaustive boundary suffix');resumed.push({w,i,m,first,nodes:q.nodes});}
console.log(JSON.stringify({area:initial.counts,retained:report.reduce((a,r)=>a+r.scanned,0),positive:report.flatMap(s=>s.positive.map(r=>[s.width,r.mask])),resumed},null,2));
