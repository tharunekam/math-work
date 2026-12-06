function localShapeSieve(config) {
  const {r,s,variableTwo,optionalR} = config;
  const period = 120;
  const moduli = [32,3,5,7,11,13,17,19,23,31,41,43,53,61,73,89,101,121,151,181,241,331,421];
  function powers(base,m){
    if(base===m)return Array(period).fill(0);
    let x=1,table=[];
    for(let k=0;k<period;k++){table.push(x);x=x*base%m;}
    return x===1?table:null;
  }
  const probes=[];
  for(const m of moduli){
    let two = variableTwo ? (m===32?Array(period).fill(0):powers(2,m)) : [16%m];
    const rr=powers(r,m),ss=powers(s,m);
    if(two&&rr&&ss)probes.push({m,two,rr,ss});
  }
  const cases=[];
  for(const rSlot of optionalR?[-1,0,1,2]:[0,1,2])for(let sSlot=0;sSlot<3;sSlot++){
    // The last two slots are interchangeable; choose one representative of each orbit.
    const swap=i=>i===1?2:i===2?1:i;
    if(3*(rSlot+1)+sSlot>3*(swap(rSlot)+1)+swap(sSlot))continue;
    for(let largest=0;largest<3;largest++){
      let remaining=null;const reductions=[];
      const twoCount=variableTwo?period:1,rCount=rSlot<0?1:period,wordCount=twoCount*rCount*period;
      for(const {m,two,rr,ss}of probes){
        function passes(id) {
          const a=id%twoCount;id=Math.floor(id/twoCount);const b=id%rCount,c=Math.floor(id/rCount);
          const row=[two[a],1,1];
          if(rSlot>=0)row[rSlot]=row[rSlot]*rr[b]%m;row[sSlot]=row[sSlot]*ss[c]%m;
          return (row[0]+row[1]+row[2]-2*row[largest])%m===0;
        }
        const next=[];
        if(remaining===null){for(let j=0;j<wordCount;j++)if(passes(j))next.push(j);}
        else for(const j of remaining)if(passes(j))next.push(j);
        if(next.length<(remaining?remaining.length:wordCount))reductions.push([m,next.length]);
        remaining=next;if(!remaining.length)break;
      }
      cases.push({rSlot,sSlot,largest,initial:wordCount,reductions,remaining:remaining.length,sample:remaining.slice(0,4)});
    }
  }
  return {config,period,cases};
}

function screenOddLevels(lo,hi) {
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
  const moduli=[5,7,9,11,13,17,19,23,25,27,29,31,37,41,43,47,49,53,59,61,67,71,73,79,81,83,89,97,101,103,107,109,113,121,125,127];
  const tables=moduli.map(m=>{
    const units=Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1),order=units.length;
    let logs;
    for(const g of units){const t=Array(m).fill(-1);let x=1,i=0;while(t[x]===-1){t[x]=i++;x=x*g%m;}if(i===order){logs=t;break;}}
    if(!logs)throw Error('unit group not cyclic');
    const allowed=new Map();
    for(let d=1;d<=order;d++)if(order%d===0){const H=units.filter(u=>logs[u]%d===0);allowed.set(d,H.some(u=>H.includes((16-u%m+m)%m)));}
    return {m,logs,allowed};
  });
  const least=new Uint32Array(hi+1);
  for(let p=2;p<=hi;p++)if(!least[p]){least[p]=p;if(p*p<=hi)for(let k=p*p;k<=hi;k+=p)if(!least[k])least[k]=p;}
  let odd=0,exponent=0,single=0,common=0,modular=0,remain=0;
  const obstructed={};
  for(let n=lo+(1-lo%2);n<=hi;n+=2){
    odd++;const primes=[];let z=n,bad=false;
    while(z>1){const p=least[z];let e=0;while(z%p===0){z/=p;e++;}primes.push(p);if(e>(p===3?5:2))bad=true;}
    if(bad){exponent++;continue;}if(primes.length===1&&primes[0]!==17){single++;continue;}
    const g=primes.reduce((a,p)=>gcd(a,p*p-1),0);
    if(2016%g!==0){common++;continue;}
    let mBad=0;
    for(const {m,logs,allowed} of tables){
      if(n%m===0||gcd(n,m)!==1)continue;
      let d=logs[m-1];for(const p of primes)d=gcd(d,logs[p%m]);
      if(!allowed.get(d)){mBad=m;break;}
    }
    if(mBad){modular++;obstructed[mBad]=(obstructed[mBad]||0)+1;}else remain++;
  }
  return {lo,hi,odd,exponent,single,common,modular,remain,obstructed};
}
export {localShapeSieve,screenOddLevels};
