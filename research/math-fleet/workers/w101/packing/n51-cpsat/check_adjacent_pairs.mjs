// Reproduce with Node.js 18+ from this directory: node check_adjacent_pairs.mjs
// Scoped to the 126- and 176-squares for N=51. Join k×(k+1) and
// (k+1)×(k+2) into a (k+1)×2(k+1) domino; leave one odd label unmatched.
// Epsilon-free finite calculations use integers, bitsets and exact comparisons.
//
// For each axis on an even-sided board, the projected intervals of pieces having
// odd span in that axis cover each transverse coordinate an even number of times.
// Hence each endpoint has even degree in the corresponding interval multigraph.
// Orient Euler circuits in the components: the signed lengths sum to zero.
// Store half of each perpendicular (even) length and test equipartition. This is
// only a necessary filter; no claim about unrestricted oblong packings follows.
function pairedAllocations(k, sink) {
  const shapes=[];
  for(let i=1;i<=51;){if(i===k){shapes.push([i,i,i+1]);i++;}else{shapes.push([i+1,i+1,2*(i+1)]);i+=2;}}
  const n=shapes.length, target=7938, prefix=[0], balance = Array.from({length:n},(_,i)=>{const [,a,b]=shapes[i];return a%2?b/2:b%2?a/2:0;});
  for(const [,a,b] of shapes)prefix.push(prefix.at(-1)+a*b/2);
  const stats={k,globalBalancePossible:true,areaSplitsExamined:0,balanced:0,byCount:{}};
  function evenBalance(mask) {let b=1n,t=0;for(let j=0;j<n;j++)if((mask & (1<<j)) && balance[j]){let v=balance[j];b|=b<<BigInt(v);t+=v;}return !(t%2) && !!(b&(1n<<BigInt(t/2)));}
  const all=(1<<n)-1;
  if(!evenBalance(all)){stats.globalBalancePossible=false;return stats;}
  function dfs(i,t,mask,count){
    if(!t){
      stats.areaSplitsExamined++; if(!evenBalance(mask)||!evenBalance(all^mask)) return;
      stats.balanced++;stats.byCount[count]=(stats.byCount[count]||0)+1;if(sink)sink(shapes,mask);return;
    }
    if(i<0||t<0||prefix[i+1]<t)return;
    const [,w,h]=shapes[i];dfs(i-1,t-w*h/2,mask|(1<<i),count+1);dfs(i-1,t,mask,count);
  }
  dfs(n-1,target,0,0);return stats;
}

// This search places the next tile at the first empty cell of the lowest unfilled
// row. For every local minimum interval the tile widths on that row must add up
// to its full width. A square's D4 symmetries allow its largest-labeled corner
// at bottom left with its short dimension horizontal (every tile span < side).
function solvePacking(shapes, side, symmetry=true) {
  const n=shapes.length, cap=(1<<n)-1, h=new Int16Array(side);
  if(shapes.reduce((s,[k,w,ht])=>s+w*ht,0)!==side*side)return {nodes:0,witness:null};
  const able=Array(1<<n);able[0]=1n;
  const limit=(1n<<BigInt(side+1))-1n,bits=Array.from({length:side+1},(_,i)=>1n<<BigInt(i));
  for(let mask=1;mask<=cap;mask++){
    let bit=mask&-mask, i=31-Math.clz32(bit), base=able[mask^bit];
    able[mask]=(base|(base<<BigInt(shapes[i][1]))|(base<<BigInt(shapes[i][2])))&limit;
  }
  let nodes=0; const path=[];
  function go(mask,bl){
    nodes++;
    if(!mask)return true;
    let x=0, y=side;
    for(let i=0;i<side;i++)if(h[i]<y){x=i;y=h[i];}
    let end=x;while(end<side&&h[end]===y)end++;
    if(!(able[mask]&bits[end-x]))return false;
    for(let pos=end;pos<side;){const a=pos,yh=h[a];while(pos<side && h[pos]===yh)pos++;
      if(yh<side && (a===0||h[a-1]>yh) && (pos===side||h[pos]>yh) && !(able[mask]&bits[pos-a]))return false;
    }
    // Every currently occupied segment above the global low point rules out any crossing tile on that row.
    for(let rest=mask;rest;rest&=rest-1){
      const bit=rest&-rest,i=31-Math.clz32(bit),[k,a,b]=shapes[i];
      for(let o=0;o<2;o++){
        if(o && a===b)continue;
        const w=o?b:a, ht=o?a:b, top=y+ht;
        if(x+w>end||top>side)continue;
        const isbl=x===0&&y===0, other=(x+w===side&&y===0)||(x===0&&top===side)||(x+w===side&&top===side);
        if(symmetry&&((isbl&&w>ht)||(other&&k>bl)))continue;
        path.push([k,x,y,w,ht]);h.fill(top,x,x+w);
        if(go(mask^bit,isbl?k:bl))return true;
        h.fill(y,x,x+w);path.pop();
      }
    }
    return false;
  }
  const ok=go(cap,Infinity);return {nodes,witness:ok?path:null};
}

// With unmatched label 1 all 26 shapes are d×2d for odd d=1,3,...,51.
// Each edge on side 126 needs at least three dominoes: two odd spans sum at
// most 102, an odd plus even span is odd, and two even spans sum to 0 mod 4.
// There are four distinct corners and at least eight boundary pieces. Area
// enumeration gives exactly ten pieces on this board. Up to D4 the numbers
// of noncorner edge pieces are precisely the five patterns below. Pattern 0
// uses largest BL with short horizontal span; patterns 1/2 fix the exceptional
// left edge and use BL>TL. For adjacent long edges (3), reflect on the TL-BR
// diagonal to take BL>TR; for opposite long edges (4), take the largest BL.
// A single fixed middle span determines the short or long label, if available.
// Check every pair of boundary boxes and fill remaining cells from first hole.
function pairedPerimeters(data) {
  const count = 10, side = 126;
  const labels = new Int16Array(count), idx = new Int16Array(53);
  const width = new Int16Array(2 * count), height = new Int16Array(2 * count);
  const corners = new Int16Array(4), mids = new Int16Array(12);
  const patterns = [[1,1,1,1], [1,1,1,2], [1,1,1,3], [1,1,2,2], [1,2,1,2]];
  const rx = new Int16Array(13), ry = new Int16Array(13), rw = new Int16Array(13), rh = new Int16Array(13);
  const rt = new Int16Array(13);
  const stats = {areas:0, nonoverlap: [0,0,0,0,0], completions: [0,0,0,0,0], witnesses: []};
  let pat = 0;
  function putRect(i,t,x,y) { rt[i]=t; rx[i]=x;ry[i]=y;rw[i]=width[t];rh[i]=height[t]; }
  function clashes(i,j){return rx[i]<rx[j]+rw[j] && rx[j]<rx[i]+rw[i] && ry[i]<ry[j]+rh[j] && ry[j]<ry[i]+rh[i];}
  function fill(size, avail) {
    if(!avail) return true;
    // Earliest vacant row is zero or the upper edge of one of the existing rectangles.
    let bestY=side, bestX=side;
    for(let j=-1;j<size;j++){
      const y=j<0?0:ry[j]+rh[j]; if(y>=bestY || y>=side) continue;
      let x=0, before=-1;
      while(x<side && before!==x){ before=x;
        for(let k=0;k<size;k++) if(rx[k]===x && ry[k]<=y && y<ry[k]+rh[k]){x+=rw[k];break;}
      }
      if(x<side){bestY=y;bestX=x;}
    }
    if(bestY===side)return false;
    for(let mask=avail;mask;mask&=mask-1){
      const bit=mask & -mask, i=31-Math.clz32(bit);
      for(let o=0;o<2;o++){
        const t=2*i+o;if(bestX+width[t]>side || bestY+height[t]>side)continue;
        putRect(size,t,bestX,bestY);let ok=true;
        for(let j=0;j<size;j++)if(clashes(j,size)){ok=false;break;}
        if(ok && fill(size+1,avail^bit))return true;
      }
    }
    return false;
  }
  function construct(avail){
    const [bl,br,tr,tl]=corners;
    putRect(0,bl,0,0);putRect(1,br,side-width[br],0);
    putRect(2,tr,side-width[tr],side-height[tr]);putRect(3,tl,0,side-height[tl]);
    for(let i=1;i<4;i++)for(let j=0;j<i;j++)if(clashes(i,j))return;
    let size=4;
    for(let edge=0;edge<4;edge++){
      let pos=edge===0?width[bl]:edge===1?height[br]:edge===2?width[tl]:height[bl];
      for(let j=0;j<patterns[pat][edge];j++){
        const t=mids[3*edge+j];
        switch(edge){case 0: putRect(size,t,pos,0);break;case 1:putRect(size,t,side-width[t],pos);break;
                     case 2:putRect(size,t,pos,side-height[t]);break;case 3:putRect(size,t,0,pos);break;}
        pos+=(edge%2?height[t]:width[t]);
        for(let m=0;m<size;m++)if(clashes(size,m))return;
        size++;
      }
    }
    stats.nonoverlap[pat]++;
    if(fill(size,avail)){
      stats.completions[pat]++;
      if(stats.witnesses.length<12) stats.witnesses.push(Array.from({length:count},(_,i)=>[labels[rt[i]>>1],rx[i],ry[i],rw[i],rh[i]]));
    }
  }
  function edgeStart(e){return e===0?width[corners[0]]:e===1?height[corners[1]]:e===2?width[corners[3]]:height[corners[0]];}
  function disjoint(a,b){
    let pa=edgeStart(a);
    for(let i=0;i<patterns[pat][a];i++){
      const ta=mids[3*a+i], ax=a===0||a===2?pa:a===1?side-width[ta]:0, ay=a===1||a===3?pa:a===0?0:side-height[ta];
      let pb=edgeStart(b);
      for(let j=0;j<patterns[pat][b];j++){
        const tb=mids[3*b+j], bx=b===0||b===2?pb:b===1?side-width[tb]:0, by=b===1||b===3?pb:b===0?0:side-height[tb];
        if(ax<bx+width[tb] && bx<ax+width[ta] && ay<by+height[tb] && by<ay+height[ta])return false;
        pb+=b%2?height[tb]:width[tb];
      }
      pa+=a%2?height[ta]:width[ta];
    }
    return true;
  }
  function middle(edge,n,required,avail) {
    const slots=patterns[pat][edge],axis=edge%2;
    if(n+1===slots) {
      for(let d=0;d<=1;d++){
        const k=d?required/2:required;if(!Number.isInteger(k)||k<1||k>51)continue;const i=idx[k];if(i<0 || !(avail & (1<<i)))continue;
        const t=2*i+(d^axis);
        mids[3*edge+n]=t;
        if(edge>0 && !disjoint(edge-1,edge))continue;
        if(edge===3 && !disjoint(3,0))continue;
        if(edge===3)construct(avail^(1<<i));else corner(edge+1,avail^(1<<i));
      }
    }else{
      for(let mask=avail;mask;mask&=mask-1){
        const bit=mask & -mask,i=31-Math.clz32(bit);
        for(let o=0;o<2;o++){
          const t=2*i+o,r=required-(axis?height[t]:width[t]);
          if(r<1 || r>(slots-n-1)*102)continue;
          mids[3*edge+n]=t;middle(edge,n+1,r,avail^bit);
        }
      }
    }
  }
  function corner(edge,avail){
    if(edge===3){
      if((pat===1||pat===2) && labels[corners[0]>>1]<labels[corners[3]>>1])return;
      middle(3,0,side-height[corners[3]]-height[corners[0]],avail);return;
    }
    const axis=edge%2;
    for(let mask=avail;mask;mask&=mask-1){
      const bit=mask & -mask,i=31-Math.clz32(bit);
      if(((pat===0||pat===4)||(pat===3&&edge===1)) && labels[i]>labels[corners[0]>>1])continue;
      for(let o=0;o<2;o++){
        const t=2*i+o,prev=corners[edge];
        corners[edge+1]=t;
        middle(edge,0,side-(axis?height[prev]+height[t]:width[prev]+width[t]),avail^bit);
      }
    }
  }
  function board(){
    stats.areas++;idx.fill(-1);
    for(let i=0;i<count;i++){const k=labels[i];idx[k]=i;width[2*i]=k;height[2*i]=2*k;width[2*i+1]=2*k;height[2*i+1]=k;}
    for(pat=0;pat<patterns.length;pat++){
      for(let i=0;i<count;i++){
        for(let o=0;o<(pat===0?1:2);o++){corners[0]=2*i+o;corner(0,((1<<count)-1)^(1<<i));}
      }
    }
  }
  for(const allocation of data){labels.set(allocation);board();}
  return stats;
}

const report = {pairedSplits:[], k1:null, k25:[], positiveFixture:null};
const small=[];
for(let k=1;k<=51;k+=2){
  const stats=pairedAllocations(k,(shapes,mask)=>{
    if(k!==1 && k!==25)return;
    const items=shapes.filter((_,j)=>mask & (1<<j));
    if(k===1){if(items.length!==10)throw Error('unexpected cardinality');small.push(items.map(s=>s[0]));}
    if(k===25)report.k25.push({items,skyline:solvePacking(items,126)});
  });
  report.pairedSplits.push(stats);
}
report.k1=pairedPerimeters(small);
report.positiveFixture=solvePacking([9,7,2,4,6,5,3].map(k=>[k,k,k+1]),16);
if(!report.positiveFixture.witness)throw Error('failed 16x16 fixture');
console.log(JSON.stringify(report,null,2));
