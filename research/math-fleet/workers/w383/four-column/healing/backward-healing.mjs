function makeEther() {
  const mask=127,seen=new Map(),pairs=[];let a=110,b=35;
  while(!seen.has(128*a+b)) {
    seen.set(128*a+b,pairs.length); pairs.push([a,b]);
    const rot=(a>>1)|((a&1)<<6);[a,b]=[rot^(a|b),a];
  }
  if(seen.get(128*a+b)!==6||pairs.length!==21)throw Error('ether orbit');
  const mod=(x,m)=>((x%m)+m)%m;
  const cell=(t,z)=>(pairs[6+mod(-z-6,15)][0]>>mod(t,7))&1;
  for(let t=0;t<7;t++)for(let z=0;z<15;z++)
    if(cell(t,z)!==(cell(t-1,z-1)^(cell(t-1,z)|cell(t-1,z+1))))throw Error('ether rule');
  return cell;
}
function healing(step) {
  const cell=makeEther(),mod=(x,m)=>((x%m)+m)%m;
  const states=4**step, mask=states-1, trans=[new Uint32Array(states),new Uint32Array(states)];
  for(let b=0;b<states;b++){
    let x=2*b;for(let v=0;v<step;v++)x=x^((x>>>1)|(x>>>2));
    let c=x&1;trans[0][b]=((b<<1)&mask)|c;trans[1][b]=((b<<1)&mask)|(1-c);
  }
  let costs=[],longest=0,orbit=[];
  const mark=new Uint32Array(states);let tick=0;
  for(let t=0;t<7;t++)for(let z=0;z<15;z++){
    let current=Uint32Array.from({length:states},(_,v)=>v),len=states,count=0;
    while(len>1){
      let nextCount=0;tick++;const q=trans[cell(t,z-count)];
      for(let i=0;i<len;i++){let n=q[current[i]];if(mark[n]!==tick){mark[n]=tick;current[nextCount++]=n;}}
      len=nextCount;count++;if(count>20*step+30)throw Error('no synchronization');
    }
    let verify=0;
    for(let i=0;i<2*step;i++)verify|=cell(t-step,z-count+1-step+i)<<i;
    if(current[0]!==verify)throw Error('preimage orientation');
    costs.push(count-step);longest=Math.max(longest,count);
  }
  let cs=new Map(),tails=[];
  for(let id=0;id<105;id++){
    let t=Math.floor(id/15),z=id%15,se=new Map(),route=[],cost=[];
    while(!se.has(15*t+z)){se.set(15*t+z,route.length);route.push(15*t+z);
      const a=costs[15*t+z];cost.push(a);t=mod(t-step,7);z=mod(z-a,15);}
    const from=se.get(15*t+z),cycle=route.slice(from),sum=cost.slice(from).reduce((u,v)=>u+v,0);
    cs.set(Math.min(...cycle),{length:cycle.length,cost:sum,cycle});
    tails.push(from);
  }
  return {step,largestReset:longest,costs,cycles:[...cs.values()],maxPreperiod:Math.max(...tails)};
}
function boundedRetreat(tab) {
  const costs=tab.costs,mod=(x,m)=>((x%m)+m)%m;
  const next=id=>15*mod(Math.floor(id/15)-1,7)+mod(id%15-costs[id],15);
  const potential=Array(105).fill(0);
  for(let id=0;id<105;id++){
    let at=id,r=0,seen=new Set();
    while(!seen.has(at)){
      seen.add(at);r+=7*costs[at]-60;at=next(at);potential[id]=Math.max(potential[id],r);
    }
  }
  for(let id=0;id<105;id++)if(7*costs[id]+potential[next(id)]>60+potential[id])throw Error('potential');
  const start=Array.from({length:7},(_,t)=>potential[15*t+9]);
  const bit=makeEther();let maxWhiteGap=0;
  for(let t=0;t<7;t++)for(let z=0;z<15;z++){let g=0;while(!bit(t,z+g))g++;maxWhiteGap=Math.max(maxWhiteGap,g);}
  if(maxWhiteGap!==6||Math.max(...start)!==53)throw Error('endpoint');
  return {potential,start,maxWhiteGap,inequality:'7 R(s) ≤ 60s+53 at starting column −6',bound:'67n ≤ 53a+764'};
}
const tables=Array.from({length:8},(_,i)=>healing(i+1));
console.log(JSON.stringify({tables,endpoint:boundedRetreat(tables[0])},null,2));
