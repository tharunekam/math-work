export function boundedProjections(S, seed, radius, options={}) {
  const tiles = seed.map(([k,x,y,w,h])=>({k,x,y})), n=tiles.length;
  if(tiles.reduce((a,t)=>a+t.k*(t.k+1),0)!==S*S) throw Error('raw area');
  const all=(1n<<BigInt(n))-1n, bound=(1n<<BigInt(S+1))-1n, levels=new Int16Array(S+1), placed=[],dead=new Set();
  let calls=0,fillCalls=0,leaves=0,foldNodes=0,capped=false,answer=null;const max=options.limit??500000;
  const lo=tiles.map(t=>Math.max(0,t.x-radius)), hi=tiles.map(t=>Math.min(S-t.k,t.x+radius));
  function recover(){
    const skyline=new Int16Array(S),real=[];
    function fold(rem){if(++foldNodes+calls+fillCalls>max){capped=true;return;}if(!rem){if(!skyline.every(v=>v===S))throw Error('bad skyline');answer=real.map(z=>z.slice());return;}
      let x=0,y=skyline[0];for(let z=1;z<S;z++)if(skyline[z]<y){y=skyline[z];x=z;}let end=x+1;while(end<S&&skyline[end]===y)end++;
      for(const [i,left,w,h] of placed){const bit=1n<<BigInt(i);if(!(rem&bit)||left!==x||w>end-x||y+h>S||Math.abs(y-tiles[i].y)>radius)continue;
        skyline.fill(y+h,x,x+w);real.push([tiles[i].k,x,y,w,h]);fold(rem^bit);real.pop();skyline.fill(y,x,x+w);if(capped||answer)return;}
    }fold(all);
  }
  function visit(x,space,rem){if(capped||answer)return;if(++calls+fillCalls+foldNodes>max){capped=true;return;}
    if(x===S){if(!rem&&space===S){leaves++;recover();}return;}
    const prior=leaves, available=[];let minK=Infinity,next=S;
    for(let pos=x+1;pos<S;pos++)if(levels[pos]){next=pos;break;}
    for(let i=0;i<n;i++){const b=1n<<BigInt(i);if(!(rem&b))continue;if(hi[i]<x)return;if(lo[i]<=x)minK=Math.min(minK,tiles[i].k);}
    const soon=Math.min(next,x+minK);const future=levels.slice(x+1,S).join(',');const key=x+'/'+space+'/'+rem.toString(16)+'/'+future;if(dead.has(key))return;
    for(let i=0;i<n;i++){const b=1n<<BigInt(i);if(!(rem&b))continue;const k=tiles[i].k,forced=hi[i]<soon;
      if(lo[i]>x){if(forced)return;continue;}
      const possible=[];for(let turn=0;turn<2;turn++){const w=k+turn,h=k+1-turn;if(x+w<=S&&h<=space)possible.push([w,h]);}
      if(!possible.length){if(forced)return;continue;}available.push([i,b,k,forced,possible]);}
    available.sort((a,b)=>Number(b[3])-Number(a[3])||b[2]-a[2]);
    const suffix=Array(available.length+1);suffix[available.length]=1n;
    for(let j=available.length-1;j>=0;j--){const prev=suffix[j+1];let z=available[j][3]?0n:prev;for(const[,h]of available[j][4])z|=prev<<BigInt(h);suffix[j]=z&bound;}
    function fill(j,remaining,mask){if(capped||answer)return;if(++fillCalls+calls+foldNodes>max){capped=true;return;}if(!(suffix[j]&(1n<<BigInt(remaining))))return;
      if(!remaining){let z=x+1;while(z<S&&!levels[z])z++;visit(z,levels[z],mask);return;}
      const [i,b,k,forced,choices]=available[j];
      if(!forced)fill(j+1,remaining,mask);
      for(const[w,h]of choices){if(h>remaining)continue;levels[x+w]+=h;placed.push([i,x,w,h]);fill(j+1,remaining-h,mask^b);placed.pop();levels[x+w]-=h;if(capped||answer)return;}
    }
    fill(0,space,rem);
    if(prior===leaves&&!capped&&!answer){if(dead.size>=120000)dead.clear();dead.add(key);}
  }
  visit(0,S,all);
  return {S,radius,calls,fillCalls,leaves,foldNodes,capped,answer};
}
