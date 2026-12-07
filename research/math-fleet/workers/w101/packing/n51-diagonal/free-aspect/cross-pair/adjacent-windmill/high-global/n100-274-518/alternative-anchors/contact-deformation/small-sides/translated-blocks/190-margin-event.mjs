import assert from 'node:assert/strict';

const project = (S,Y,input,limit,firstRoot=0,lastRoot=Infinity,margin=29,tiny=3)=>{
 const P=input.map(([w,h,...rest],index)=>[Math.min(w,h),Math.max(w,h),index]).sort((a,b)=>b[1]-a[1]||b[0]-a[0]||a[2]-b[2]), ks=P.map(t=>t[0]), hs=P.map(t=>t[1]), n=P.length; if(n>30||P.reduce((v,q)=>v+q[0]*q[1],0)!==S*Y)throw Error('inventory');
 const all=(1<<n)-1,middle=n>>1,lower=(1<<middle)-1,hi=(1n<<BigInt(S+1))-1n,levels=new Int32Array(Y+1),trace=[],heightMemo=new Map(),dead=new Set();
 let nodes=0,profiles=0,geometry=0,roots=0,last=-1,interrupted=-1,capped=false,witness=null;
 function possible(m,width,H){if(!width)return true;if(!m||width>S||H<=0)return false;H=Math.min(H,hs[0]);let memo=heightMemo.get(H);if(!memo){memo=[new Map([[0,1n]]),new Map([[0,1n<<BigInt(S)]])];heightMemo.set(H,memo);}
 function bits(word,reverse){let t=memo[reverse].get(word);if(t!==undefined)return t;const b=word&-word,i=31-Math.clz32(b)+(reverse?middle:0),k=ks[i],p=bits(word^b,reverse);t=p;if(hs[i]<=H)t|=reverse?p>>BigInt(k):p<<BigInt(k);if(k<=H)t|=reverse?p>>BigInt(hs[i]):p<<BigInt(hs[i]);t&=hi;memo[reverse].set(word,t);return t;}return !!(bits(m&lower,0)&(bits(m>>>middle,1)>>BigInt(S-width)));}
 function recover(){const surface=new Int32Array(S),result=[];
 function put(m){geometry++;if(!m){witness=result.map(z=>[...z]);return true;}let y=Y,x=0;for(let i=0;i<S;i++)if(surface[i]<y){x=i;y=surface[i];}let end=x+1;while(end<S&&surface[end]===y)end++;
 for(const[i,y0,w,h] of trace){if(y0!==y||!(m&(1<<i))||x+w>end||(ks[i]<=tiny&&(x<margin||x+w>S-margin)))continue;surface.fill(y+h,x,x+w);result.push([P[i][2],x,y,w,h]);if(put(m^(1<<i)))return true;result.pop();surface.fill(y,x,x+w);}return false;}return put(all);}
 function event(y,rem){if(++nodes>limit){capped=true;return;}let next=Y,released=0,key=rem+':';for(let z=y+1;z<Y;z++){if(!levels[z])continue;next=Math.min(next,z);released+=levels[z];if(!possible(rem,released,Y-next))return;key+=String.fromCharCode(z,levels[z]);}if(next===Y){if(!rem&&levels[Y]===S){profiles++;recover();}return;}if(dead.has(key))return;let before=profiles;fill(next,levels[next],rem,0);if(!witness&&!capped&&profiles===before){if(dead.size>180000)dead.clear();dead.add(key);}}
 function fill(y,w,rem,start){if(capped||witness||roots>=lastRoot&&y===0&&w>0)return;if(!w){if(y){event(y,rem);return;}let root=roots++;if(root<firstRoot||root>=lastRoot)return;event(0,rem);if(capped)interrupted=root;else last=root;return;}const later=rem&(-1<<start);if(!possible(later,w,Y-y))return;for(let v=later;v&&!capped&&!witness;v&=v-1){const bit=v&-v,i=31-Math.clz32(bit),k=ks[i];for(let turn=0;turn<1+(ks[i]!==hs[i]);turn++){const width=turn?hs[i]:k,h=turn?k:hs[i];if(width>w||y+h>Y||(!i&&2*y+h>Y)||(k<=tiny&&(y<margin||y+h>Y-margin)))continue;levels[y+h]+=width;trace.push([i,y,width,h]);fill(y,w-width,rem^bit,i+1);trace.pop();levels[y+h]-=width;}}}
 fill(0,S,all,0);return {S,Y,firstRoot,lastRoot:Number.isFinite(lastRoot)?lastRoot:null,nodes,profiles,geometry,roots,last,interrupted,capped,witness};
};

const labels = [1, 2, 3, ...Array.from({length: 22}, (_, i) => 29 + i)];
const inventory = labels.map(k => [k, k + 1]);
let first = 0;
for (;;) {
  const r = project(190, 190, inventory, 2500000, first, Infinity, 29, 3);
  console.log(JSON.stringify(r));
  assert.equal(r.profiles, 0);
  assert.equal(r.witness, null);
  if (!r.capped) {
    assert.equal(r.last, 19526);
    break;
  }
  assert(r.interrupted > first);
  first = r.interrupted;
}
