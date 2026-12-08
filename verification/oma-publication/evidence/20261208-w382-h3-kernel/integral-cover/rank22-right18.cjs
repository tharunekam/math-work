function enumerateFreeMasks(span,rank,caps,callback) {
  const blockers=Array.from({length:span},(_,i)=>{
    const trip=[];
    for(let d=1;3*d<=i;d++){
      let lo=0,hi=0;
      for(const j of [i-d,i-2*d,i-3*d])if(j<32)lo|=1<<j;else hi|=1<<(j-32);
      trip.push([lo,hi]);
    }
    return trip;
  });
  let nodes=0,count=0;
  function search(i,k,lo,hi){
    nodes++;
    if(k===0){callback((lo>>>0)+2**32*(hi>>>0));count++;return;}
    if(caps[span-i]<k)return;
    search(i+1,k,lo,hi);
    for(const [a,b] of blockers[i])if((lo&a)===a&&(hi&b)===b)return;
    search(i+1,k-1,i<32?lo|(1<<i):lo,i<32?hi:hi|(1<<(i-32)));
  }
  search(0,rank,0,0);
  return {rank,span,count,nodes};
}

function dynamicRightHalf(word, caps, options={}) {
  const n=90,start=45;
  const yes=new Uint8Array(n);
  for(let i=0;i<start;i++)yes[i]=Math.floor(word/2**i)%2;
  let banned=new Uint8Array(n);
  for(let i=start;i<n;i++)for(let d=1;3*d<=i;d++)if(yes[i-d]&&yes[i-2*d]&&yes[i-3*d]){banned[i]=1;break;}
  const update=options.update??Array.from({length:n},(_,x)=>{
    const rules=[];
    for(let y=Math.max(start,x+1);y<n;y++)for(let d=1;3*d<=y;d++){
      const positions=[y-d,y-2*d,y-3*d],index=positions.indexOf(x);
      if(index>=0){positions.splice(index,1);rules.push([y,...positions]);}
    }
    return rules;
  });
  function bounds(from,banned){
    const upper=new Uint8Array(n+1);
    for(let i=n-1;i>=from;i--){
      upper[i]=upper[i+1]+(banned[i]?0:1);
      if(!banned[i])for(const len of [4,7,12,14,16,18,20,22,24,26,29]){
        if(i+len>n)break;
        upper[i]=Math.min(upper[i],caps[len]+upper[i+len]);
      }
    }
    return upper;
  }
  let nodes=0,branches=0,rootBound;
  function visit(i,k,forbidden,upper){
    nodes++;
    if(k===0)return true;
    while(i<n&&forbidden[i])i++;
    if(upper[i]<k)return false;
    branches++;
    if(visit(i+1,k,forbidden,upper))return true;
    yes[i]=1;
    const child=forbidden.slice();
    let changed=false;
    for(const [j,a,b] of update[i])if(!child[j]&&yes[a]&&yes[b]){child[j]=1;changed=true;}
    const outcome=visit(i+1,k-1,child,changed?bounds(i+1,child):upper);
    yes[i]=0;
    return outcome;
  }
  const upper=bounds(45,banned);
  rootBound=upper[45];const feasible=visit(45,options.need??18,banned,upper);
  return {word,feasible,nodes,branches,rootBound};
}

function exactCaps(end, supplied=[]) {
  const rows=supplied.length?supplied.slice():[{n:0,cap:0,witness:0,states:0}];
  for(let n=rows.length;n<=end;n++) {
    const target=rows[n-1].cap+1;
    const blockers=Array.from({length:n},(_,i)=>{
      const low=[],high=[];
      for(let d=1;3*d<=i;d++){
        let l=0,h=0;for(let t=1;t<=3;t++){let j=i-t*d;if(j<32)l|=1<<j;else h|=1<<(j-32);}
        low.push(l);high.push(h);
      }
      return[low,high];
    });
    let states=0,hit=null;
    function visit(i,need,low,high) {
      states++;
      if(need===0){hit=(low>>>0)+(high>>>0)*2**32;return true;}
      if(i>=n||(i>0&&rows[n-i].cap<need))return false;
      const [lm,hm]=blockers[i];
      let ok=true;
      for(let j=0;j<lm.length;j++)if((low&lm[j])===lm[j]&&(high&hm[j])===hm[j]){ok=false;break;}
      if(ok&&visit(i+1,need-1,i<32?low|(1<<i):low,i<32?high:high|(1<<(i-32))))return true;
      return visit(i+1,need,low,high);
    }
    const yes=visit(0,target,0,0);
    rows.push({n,cap:yes?target:target-1,witness:yes?hit:rows[n-1].witness,states});
  }
  return rows;
}

// A one-point extension can raise the extremal capacity by at most one. Inductively
// decide that one possible increase, with all shorter suffixes already proved.
const rankCaps = exactCaps(45);
for (const {n, cap, witness} of rankCaps) {
  const sites = Array.from({length: n}, (_, i) => Math.floor(witness / 2**i) % 2);
  if (sites.reduce((a, b) => a+b, 0) !== cap) throw Error('invalid extremal witness');
  for (let step = 1; 3*step < n; step++) {
    for (let start = 0; start+3*step < n; start++) {
      if ([0,1,2,3].every(j => sites[start+j*step])) throw Error('progression in witness');
    }
  }
}
const spanCaps = rankCaps.map(row => row.cap);
const simpleWindows = Array.from({length: 90}, (_, i) => {
  const rules = [];
  for (let d = 1; 2*d <= i && i+d < 90; d++) rules.push([i+d, i-d, i-2*d]);
  return rules;
});
const total = {boards: 0, states: 0, splits: 0, root_closures: 0};
const enumeration = enumerateFreeMasks(45, 22, spanCaps, word => {
  const result = dynamicRightHalf(word, spanCaps, {need: 19, update: simpleWindows});
  if (result.feasible) throw Error('unexpected rank-19 right continuation ' + word);
  total.boards++;
  total.states += result.nodes;
  total.splits += result.branches;
  total.root_closures += Number(result.nodes === 1);
});
console.log(JSON.stringify({enumeration, total}, null, 2));
