/** Exact skyline search on a fixed square. Each selectable rectangle has a
 * raw inventory. Two placed panels cannot use the same oblong index. */
export function labeledSkyline(side,rawTarget,panels,maxPanels,dual=null,nodeBudget=500000) {
  const target=BigInt('0x'+rawTarget), labels=[], ids=new Map();
  for(let m=target;m;m&=m-1n){const b=m&-m;ids.set(b,labels.length);labels.push(b.toString(2).length);}
  const n=labels.length,full=(1n<<BigInt(n))-1n,weights=dual?.[1]??Array(n).fill(0),scale=dual?.[0]??1;
  const sumA=labels.reduce((a,k)=>a+k*(k+1),0);if(sumA!==side*side)throw Error('Wrong raw target area');
  let table=[],distinct=new Set();
  for(let [w,h,hex]of panels){
    const raw=BigInt('0x'+hex);if(raw&~target)throw Error('External label');
    let cost=0,area=0,m=0n,count=0;
    for(let v=raw;v;v&=v-1n){const i=ids.get(v&-v);m|=1n<<BigInt(i);cost+=weights[i];area+=labels[i]*(labels[i]+1);count++;}
    if(cost>scale||area!==w*h||w<1||h<1)throw Error('Unsound panel/dual');
    for(let [u,v]of w===h?[[w,h]]:[[w,h],[h,w]]){const key=u+'/'+v+'/'+hex;if(distinct.has(key))continue;distinct.add(key);table.push({w:u,h:v,m,cost,count,hex});}
  }
  table.sort((a,b)=>b.count-a.count||b.w*b.h-a.w*a.h);
  const possible=new Map(),capMask=(2n<<BigInt(side))-1n,dead=new Map(),trail=[];
  function spans(rem) {
    if(possible.has(rem))return possible.get(rem);
    let out=1n;for(let i=0,m=rem;m;i++,m>>=1n)if(m&1n){let v=out<<BigInt(labels[i]);out=(out|v|(v<<1n))&capMask;}
    if(possible.size<80000)possible.set(rem,out);
    return out;
  }
  const P=Array.from({length:side+1},(_,j)=>1n<<BigInt(j));
  let nodes=0,limited=false,found=null,geometric=0,dualCuts=0,memoHits=0;
  function go(row,rem,cost){
    if(++nodes>nodeBudget){limited=true;return false;}
    if(!rem){if(row.length!==2||row[0]!==side||row[1]!==side)throw Error('Missing area');found=trail.slice();return true;}
    const budget=maxPanels-trail.length;if(!budget||cost>budget*scale){dualCuts++;return false;}
    const direct=String.fromCharCode(...row),rev=[];
    let u=0;for(let i=row.length-2;i>=0;i-=2){u+=row[i]-(i?row[i-2]:0);rev.push(u,row[i+1]);}
    const reflect=String.fromCharCode(...rev),key=rem.toString(36)+':'+(direct<reflect?direct:reflect);
    if((dead.get(key)??-1)>=budget){memoHits++;return false;}
    let best=side,at=0;for(let i=0;i<row.length;i+=2)if(row[i+1]<best){best=row[i+1];at=i;}
    const x=at?row[at-2]:0,y=best,gap=row[at]-x,S=spans(rem);
    for(let k=0;k<row.length;k+=2)if(!(S&P[side-row[k+1]])){geometric++;return false;}
    for(const h of new Set(row.filter((_,i)=>i%2===1&&row[i]<side))){let prev=0,open=0;for(let j=0;j<row.length;j+=2){if(row[j+1]<=h)open+=row[j]-prev;else if(open){if(!(S&P[open])){geometric++;return false;}open=0;}prev=row[j];}if(open&&!(S&P[open])){geometric++;return false;}}
    for(const p of table){if(p.w>gap||y+p.h>side||(p.m&rem)!==p.m)continue;
      const next=[],add=(end,z)=>{if(next.length&&next[next.length-1]===z)next[next.length-2]=end;else next.push(end,z);};
      for(let j=0;j<row.length;j+=2){if(j!==at)add(row[j],row[j+1]);else{add(x+p.w,y+p.h);if(p.w<gap)add(row[j],y);}}
      trail.push([p.hex,x,y,p.w,p.h]);if(go(next,rem^p.m,cost-p.cost))return true;
      trail.pop();if(limited)return false;
    }
    if(dead.size<100000)dead.set(key,budget);return false;
  }
  go([side,0],full,weights.reduce((a,b)=>a+b,0));
  return {status:found?'witness':limited?'partial':'excluded',nodes,maxPanels,dualCuts,geometric,memoHits,solution:found};
}
