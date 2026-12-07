// Geometry tested by packAffineClasses extends the W101 exact-square solver at
// 24cd5d7ad362f4f4765b48718c9c764779619b1e to finite sets of allowed
// rectangular shapes. Each panel group includes the transpose of every shape.
export function minimumPartitions(cat,mask){
 const classes=new Map(),members=new Map();
 for(const shape of cat.collection){const key=shape.mask.toString(16);if(!classes.has(key))classes.set(key,{key,mask:shape.mask,sizes:[]});classes.get(key).sizes.push(shape);}
 const options=[...classes.values()];
 for(let bit=1n;bit<=mask;bit<<=1n)if(bit&mask)members.set(bit,options.filter(q=>q.mask&bit));
 const memo=new Map([[0n,0]]);
 function choices(rem){let best=null;for(const [bit,set]of members)if(bit&rem){let c=set.filter(q=>(q.mask&rem)===q.mask);if(!best||c.length<best.length)best=c;if(c.length===1)break;}return best;}
 function cost(rem){if(memo.has(rem))return memo.get(rem);let n=100;for(const q of choices(rem))n=Math.min(n,1+cost(rem^q.mask));memo.set(rem,n);return n;}
 const minimum=cost(mask),out=[];const take=[];
 function get(rem){if(!rem){out.push(take.slice());return;}for(const q of choices(rem))if(1+cost(rem^q.mask)===cost(rem)){take.push(q.key);get(rem^q.mask);take.pop();}}
 get(mask);return {minimum,out,classes,memo:memo.size};
}
export function packAffineClasses(side,groups,quota=Infinity) {
  if(groups.length>28)throw Error('32-bit label mask exceeded');
  const n=groups.length, full=2**n-1, heights=new Uint16Array(side), path=[];
  if(groups.reduce((a,rows)=>a+rows[0].w*rows[0].h,0)!==side*side)throw Error('area mismatch');
  const allSums=new Map([[0,1n]]), limit=(1n<<BigInt(side+1))-1n;
  const bits=Array.from({length:side+1},(_,j)=>1n<<BigInt(j)), dead=new Set();
  function sums(mask){
    const known=allSums.get(mask);if(known!==undefined)return known;
    const bit=mask&-mask, group=groups[31-Math.clz32(bit)], prev=sums(mask^bit);
    let result=prev;for(const shape of group)result|=prev<<BigInt(shape.w);result&=limit;
    allSums.set(mask,result);return result;
  }
  let nodes=0,cut=false, solution=null;
  function visit(mask) {
    if(!mask){solution=path.slice();return true;}
    if(++nodes>quota){cut=true;return false;}
    const lengths=sums(mask), levels=new Set(), runs=[];
    for(let i=0;i<side;){const h=heights[i];let j=i+1;while(j<side&&heights[j]===h)j++;
      if(!(bits[side-h]&lengths))return false;
      runs.push([i,j,h]);levels.add(h);i=j;
    }
    const orientedOptions=(a,b,h)=>{
      const moves=[];for(let i=0;i<n;i++)if(mask&(1<<i)){
        const k=i,bc=1<<i;for(const {w,h:t} of groups[i]){
          if(w>b-a||t+h>side)continue;
          if(mask===full&&w>t)continue;
          const after=sums(mask^bc);
          if(!(after&bits[b-a-w])||!(after&bits[side-h-t]))continue;
          moves.push([bc,k,w,t]);
        }
      }
      return moves;
    };
    let moves=null, chosenX,chosenY;
    for(let i=0;i<runs.length;i++){
      const [a,b,h]=runs[i];if(h===side || i>0&&runs[i-1][2]<h || i+1<runs.length&&runs[i+1][2]<h)continue;
      const opts=orientedOptions(a,b,h);
      if(!opts.length)return false;
      if(moves===null||opts.length<moves.length){moves=opts;chosenX=a;chosenY=h;}
    }
    // A horizontal cut at each frontier height contains independent unfilled
    // intervals. The lengths of each interval and their union must be realizable.
    for(const level of levels){
      if(level===side)continue;
      let segment=0,total=0;
      for(const [a,b,h] of runs){
        if(h<=level)segment+=b-a;
        else if(segment){if(!(lengths&bits[segment]))return false;total+=segment;segment=0;}
      }
      if(segment){if(!(lengths&bits[segment]))return false;total+=segment;}
      if(!(lengths&bits[total]))return false;
    }
    const profile=runs.map(([a,b,h])=>String.fromCharCode(b-a,h));
    const f=profile.join(''),r=profile.reverse().join('');
    const key=mask+':'+(f<r?f:r);
    if(dead.has(key))return false;
    for(const [bit,k,w,t] of moves){
      heights.fill(chosenY+t,chosenX,chosenX+w);path.push([k,chosenX,chosenY,w,t]);
      if(visit(mask^bit))return true;
      path.pop();heights.fill(chosenY,chosenX,chosenX+w);if(cut)return false;
    }
    if(dead.size<125000)dead.add(key);
    return false;
  }
  visit(full);
  return {nodes,status:solution?'found':cut?'limit':'exhausted',placements:solution};
}


