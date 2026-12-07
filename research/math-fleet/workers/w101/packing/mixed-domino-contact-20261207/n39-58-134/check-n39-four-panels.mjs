import {readFileSync} from "node:fs";

function panelSubsets(W,H,K){
 const n=K.length,m=n>>1,area=W*H,buckets=new Map();
 function half(i,end,sum,mask,emit){if(sum>area)return;if(i===end){emit(sum,mask);return}half(i+1,end,sum,mask,emit);let k=K[i];if((k<=W&&k+1<=H)||(k+1<=W&&k<=H))half(i+1,end,sum+k*(k+1),mask|(1<<i),emit)}
 half(0,m,0,0,(s,mask)=>{if(!buckets.has(s))buckets.set(s,[]);buckets.get(s).push(mask)});
 const a=[];half(m,n,0,0,(s,mask)=>{for(const p of buckets.get(area-s)??[])a.push(p|mask)});
 return a;
}

function tileRect(W,H,K){
 const count=K.length, all=(1<<count)-1, limit=(1n<<BigInt(Math.max(W,H)+1))-1n;
 const one=Array.from({length:Math.max(W,H)+1},(_,k)=>1n<<BigInt(k)),height=Array(W).fill(0), stack=[],sums=[1n];let nodes=0;
 function reach(mask){if(sums[mask]!==undefined)return sums[mask];const b=mask&-mask,k=K[31-Math.clz32(b)],p=reach(mask^b);return sums[mask]=(p|(p<<BigInt(k))|(p<<BigInt(k+1)))&limit}
 function visit(mask){nodes++;if(!mask)return stack.map(q=>q.slice());let y=H,x=0;
  for(let i=0;i<W;i++)if(height[i]<y){x=i;y=height[i]}
  const allowed=reach(mask);
  for(const h of new Set(height)){if(h===H)continue;if(!(one[H-h]&allowed))return null;let w=0;
   for(let i=0;i<=W;i++){if(i<W&&height[i]<=h){w++;continue}if(w&&!(one[w]&allowed))return null;w=0}}
  const largest=K[31-Math.clz32(mask)];let span=0,run=0;
  for(const h of height){run=(h<=H-largest)?run+1:0;span=Math.max(span,run)}if(span<largest)return null;
  let right=x+1;while(right<W&&height[right]===y)right++;
  for(let i=count-1;i>=0;i--){const b=1<<i,k=K[i];if(!(mask&b))continue;for(const [w,h]of [[k,k+1],[k+1,k]]){if(x+w>right||y+h>H)continue;
   for(let j=x;j<x+w;j++)height[j]+=h;
   stack.push([k,x,y,w,h]);let ans=visit(mask^b);if(ans)return ans;stack.pop();for(let j=x;j<x+w;j++)height[j]-=h;
  }}return null;
 }
 const placements=visit(all);return {nodes,placements};
}

const input=JSON.parse(readFileSync(new URL("./n39-four-panel-results.json",import.meta.url),"utf8"));
const labels=input.labels, all=(1<<labels.length)-1;
for(const system of input.systems) {
  const sets=system.panels.map(([, ,w,h])=>panelSubsets(w,h,labels));
  const [, ,smallW,smallH]=system.panels[2], positives=[];
  for(const m of sets[2]) {
    const z=tileRect(smallW,smallH,labels.filter((_,i)=>m>>i&1));
    if(z.placements)positives.push(m);
  }
  if(positives.length!==1)throw Error("unexpected small panel census");
  const rest=all^positives[0], [left,right,,last]=sets.map(s=>s.filter(m=>(m&positives[0])===0));
  const tail=new Set(last), firsts=new Set();let assignments=0;
  for(const a of left)for(const b of right)if(!(a&b)&&tail.has(rest^a^b)){firsts.add(a);assignments++;}
  const [, ,w,h]=system.panels[0];let nodes=0, feasible=0;
  for(const m of firsts){
    const v=labels.filter((_,i)=>m>>i&1);
    if(v.length>1&&v.at(-1)+v.at(-2)>Math.max(w,h))continue;
    const z=tileRect(w,h,v);nodes+=z.nodes;if(z.placements)feasible++;
  }
  if(assignments!==system.areaAssignments||firsts.size!==system.stages[0].masks||
     nodes!==system.stages[0].nodes||feasible!==0)throw Error("failed replay");
  console.log(JSON.stringify({smallW,smallH,unique:positives[0],assignments,firstPanel:[w,h],inventories:firsts.size,nodes,feasible}));
}
