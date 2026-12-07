// Replays an ordinal shard of the 126-square search with exactly 11 original
// oblongs from 1..51. See check_boundary.cpp for the independent native version.
// Visit each area subset in descending include-before-exclude order. Enumerate
// all five edge topologies up to D4. Each orientation has maximum span 52; only
// adjacent boundary strips can intersect because 2*52<126. Fill interiors at
// the first empty cell. For a single remaining rectangle, its two first moments
// uniquely determine its center; check both orientations and all pairwise bounds.
function sweep(lo, hi, count = 11, patternChoice = -1) {
  const side = 126, target = 7938;
  const prefix = new Int32Array(52), half = new Int32Array(52);
  const labels = new Int16Array(count), idx = new Int16Array(53);
  const width = new Int16Array(2 * count), height = new Int16Array(2 * count);
  const corners = new Int16Array(4), mids = new Int16Array(12);
  const patterns = [[1,1,1,1], [1,1,1,2], [1,1,1,3], [1,1,2,2], [1,2,1,2]];
  const rx = new Int16Array(13), ry = new Int16Array(13), rw = new Int16Array(13), rh = new Int16Array(13);
  const rt = new Int16Array(13);
  const stats = {areas:0, nonoverlap: [0,0,0,0,0], completions: [0,0,0,0,0], witnesses: []};
  let ord = 0, pat = 0;
  for(let k=1;k<=51;k++){ half[k] = k*(k+1)/2; prefix[k] = prefix[k-1]+half[k]; }
  function putRect(i,t,x,y) { rt[i]=t; rx[i]=x;ry[i]=y;rw[i]=width[t];rh[i]=height[t]; }
  function clashes(i,j){return rx[i]<rx[j]+rw[j] && rx[j]<rx[i]+rw[i] && ry[i]<ry[j]+rh[j] && ry[j]<ry[i]+rh[i];}
  function fill(size, avail) {
    if(!avail) return true;
    if ((avail & (avail-1)) === 0) {
      const i=31-Math.clz32(avail), area=width[2*i]*height[2*i];
      let mx=side*side*side, my=mx;
      for(let j=0;j<size;j++){const a=rw[j]*rh[j]; mx-=a*(2*rx[j]+rw[j]);my-=a*(2*ry[j]+rh[j]);}
      if(mx%area || my%area)return false;
      const u=mx/area, v=my/area;
      for(let o=0; o<2; o++){ const t=2*i+o, w=width[t], h=height[t], x=(u-w)/2, y=(v-h)/2;
         if(!Number.isInteger(x)||!Number.isInteger(y)||x<0||y<0||x+w>side||y+h>side)continue;
         putRect(size,t,x,y);let ok=true;for(let j=0;j<size;j++)if(clashes(size,j)){ok=false;break;} if(ok)return true;
      } return false;
    }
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
    let size=4;
    for(let edge=0;edge<4;edge++){
      let pos=edge===0?width[bl]:edge===1?height[br]:edge===2?width[tl]:height[bl];
      for(let j=0;j<patterns[pat][edge];j++){
        const t=mids[3*edge+j];
        switch(edge){case 0: putRect(size,t,pos,0);break;case 1:putRect(size,t,side-width[t],pos);break;
                     case 2:putRect(size,t,pos,side-height[t]);break;case 3:putRect(size,t,0,pos);break;}
        pos+=(edge%2?height[t]:width[t]);
        // Own edge is a contiguous partition and opposite strips are disjoint (2*52<126).
        // The four adjacent strips have passed the pairwise disjointness test in middle().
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
        const k=required-d;if(k<1||k>51)continue;const i=idx[k];if(i<0 || !(avail & (1<<i)))continue;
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
          if(r<1 || r>(slots-n-1)*52)continue;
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
    for(let i=0;i<count;i++){const k=labels[i];idx[k]=i;width[2*i]=k;height[2*i]=k+1;width[2*i+1]=k+1;height[2*i+1]=k;}
    const cap=count===9?1:count===10?2:5;
    for(pat=0;pat<cap;pat++){
      if(patternChoice>=0 && patternChoice!==pat)continue;
      for(let i=0;i<count;i++){
        for(let o=0;o<(pat===0?1:2);o++){corners[0]=2*i+o;corner(0,((1<<count)-1)^(1<<i));}
      }
    }
  }
  function subsets(k,r,t){
    if(ord>=hi)return;
    if(!r){if(!t){if(ord>=lo)board();ord++;}return;}
    if(k<r || t<prefix[r] || t>prefix[k]-prefix[k-r])return;
    labels[count-r]=k;subsets(k-1,r-1,t-half[k]);subsets(k-1,r,t);
  }
  subsets(51,count,target);return stats;
}
const [first,last]=process.argv.slice(2).map(Number);
if(!Number.isSafeInteger(first)||!Number.isSafeInteger(last)||first<0||last<first||last>995688){
  throw Error('expected two subset ordinals 0 <= FIRST <= END <= 995688');
}
console.log(JSON.stringify(sweep(first,last),null,2));
