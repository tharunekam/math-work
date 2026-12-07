export function rectangularRooms(tiles) {
  const xs = [...new Set(tiles.flatMap(([,x,,w]) => [x,x+w]))].sort((a,b) => a-b);
  const ys = [...new Set(tiles.flatMap(([,,y,,h]) => [y,y+h]))].sort((a,b) => a-b);
  const rooms = [];
  for (const x of xs) for (const endX of xs) if (endX > x) {
    for (const y of ys) for (const endY of ys) if (endY > y) {
      const contained = tiles.filter(([,a,b,w,h]) => a>=x && b>=y && a+w<=endX && b+h<=endY);
      const area = contained.reduce((sum,tile) => sum+tile[3]*tile[4],0);
      if (area === (endX-x)*(endY-y)) rooms.push({x,y,w:endX-x,h:endY-y,keys:contained.map(t=>t[0]).sort((a,b)=>a-b)});
    }
  }
  return rooms;
}

export function roomTrades(w,h,allowed,maxPieces=7) {
  const area=k=>k*(k+1), target=w*h, best=new Map();
  const keys=[...new Set(allowed)].filter(k=>k<=Math.min(w,h) && k+1<=Math.max(w,h)).sort((a,b)=>b-a);
  let subsets=0, nodes=0, enumerated=0;
  const sums=[0]; for(const k of keys)sums.push(sums.at(-1)+area(k));
  function fill(chosen) {
    const heights=new Int32Array(w),placed=[],taken=new Set();
    function walk() {
      nodes++;
      let x=0;for(let i=1;i<w;i++) if(heights[i]<heights[x])x=i;
      const y=heights[x];if(y===h)return placed.map(r=>r.slice());
      let end=x+1;while(end<w && heights[end]===y)end++;
      for(const k of chosen){if(taken.has(k))continue;
        for(let turn=0;turn<2;turn++){const dx=k+turn,dy=k+1-turn;
          if(x+dx>end||y+dy>h)continue;
          heights.fill(y+dy,x,x+dx);
          placed.push([k,x,y,dx,dy]);taken.add(k);
          const yes=walk();if(yes)return yes;
          taken.delete(k);placed.pop();heights.fill(y,x,x+dx);
        }
      }
      return null;
    }
    return walk();
  }
  function choose(start,remaining,slots,a) {
    enumerated++;
    if(!remaining){subsets++;const g=fill(a);if(g){let m=a.reduce((m,k)=>m|(1n<<BigInt(k-1)),0n).toString(16);best.set(m,g);}return;}
    if(!slots||start===keys.length||sums[Math.min(keys.length,start+slots)]-sums[start]<remaining)return;
    for(let i=start;i<keys.length;i++){if(sums[Math.min(keys.length,i+slots)]-sums[i]<remaining)break;let d=area(keys[i]);if(d>remaining)continue;a.push(keys[i]);choose(i+1,remaining-d,slots-1,a);a.pop();}
  }
  choose(0,target,maxPieces,[]);
  return {subsets,nodes,enumerated,layouts:[...best.entries()]};
}

export function fillReleased(source, removed, eligible, limit=2500, maxAnswers=1) {
  const pieces=source.filter(t=>removed.includes(t[0]));
  const n=pieces.length, adj=pieces.map(()=>[]),groups=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const [,x,y,w,h]=pieces[i],[,X,Y,W,H]=pieces[j];
    if(((x+w===X||X+W===x)&&Math.min(y+h,Y+H)>Math.max(y,Y)) ||
       ((y+h===Y||Y+H===y)&&Math.min(x+w,X+W)>Math.max(x,X))){adj[i].push(j);adj[j].push(i);}
  }
  const seen=new Set();for(let i=0;i<n;i++)if(!seen.has(i)){let indexes=[i];seen.add(i);for(let j=0;j<indexes.length;j++)for(const k of adj[indexes[j]])if(!seen.has(k)){seen.add(k);indexes.push(k);}groups.push(indexes.map(j=>pieces[j]));}
  const components=groups.map(ar=>{const x=Math.min(...ar.map(t=>t[1])),y=Math.min(...ar.map(t=>t[2])),w=Math.max(...ar.map(t=>t[1]+t[3]))-x,h=Math.max(...ar.map(t=>t[2]+t[4]))-y,space=Array(h).fill(0n),sz=ar.reduce((n,t)=>n+t[3]*t[4],0);for(const [,a,b,u,v]of ar){let word=((1n<<BigInt(u))-1n)<<BigInt(a-x);for(let row=b-y;row<b+v-y;row++)space[row]|=word;}return{x,y,w,h,space,sz};}).sort((a,b)=>a.sz-b.sz);
  let nodes=0,capped=false,answers=[],poses=[];const avail=new Set(eligible),bySize=[...avail].sort((a,b)=>b-a);
  function areaOK(g) {let bits=1n,cap=(1n<<BigInt(g.sz+1))-1n;for(const k of bySize)if(avail.has(k)&&k<=Math.min(g.w,g.h)&&k+1<=Math.max(g.w,g.h)&&k*(k+1)<=g.sz)bits=(bits|bits<<BigInt(k*(k+1)))&cap;return Boolean((bits>>BigInt(g.sz))&1n);}
  const blocked=components.some(g=>!areaOK(g));
  function dfs(i,skip){
    if(nodes++>=limit){capped=true;return;}
    if(i===components.length){answers.push(poses.map(t=>t.slice()));return;}
    const g=components[i];
    if(skip<0&&!areaOK(g))return;
    let row=Math.max(0,skip);while(row<g.h&&!g.space[row])row++;
    if(row===g.h){dfs(i+1,-1);return;}
    const word=g.space[row],x=(word&-word).toString(2).length-1,tail=word>>BigInt(x),span=(tail^(tail+1n)).toString(2).length-1;
    for(const k of bySize)if(avail.has(k)&&k<=span&&k<=g.h-row){
      for(let t=0;t<2;t++){const w=k+t,h=k+1-t;if(w>span||row+h>g.h)continue;const mask=((1n<<BigInt(w))-1n)<<BigInt(x);
        let j=row;while(j<row+h&&(g.space[j]&mask)===mask)j++;if(j!==row+h)continue;
        for(j=row;j<row+h;j++)g.space[j]^=mask;avail.delete(k);poses.push([k,g.x+x,g.y+row,w,h]);
        dfs(i,row);poses.pop();avail.add(k);for(j=row;j<row+h;j++)g.space[j]^=mask;
        if(capped||answers.length>=maxAnswers)return;
      }
    }
  }
  if(!blocked)dfs(0,-1);
  return{nodes,capped,answers,components:components.length,blocked};
}
