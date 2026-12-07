/** Given physical square seeds and a physical partner index, enumerate raw inventories that would finish the prefix using a third square. The side and remaining label count are exact; coordinates are a separate requirement. */
export function threeSquareResiduals(n,seeds,index,cap=26) {
  const full=(1n<<BigInt(n))-1n,total=n*(n+1)*(n+2)/3,cache=new Map(),results=new Map();
  const areaAndCount=m=>{if(cache.has(m))return cache.get(m);let a=0,c=0;
    for(let t=m;t;t&=t-1n){const k=(t&-t).toString(2).length;a+=k*(k+1);c++;}
    const s=Math.sqrt(a);if(!Number.isInteger(s))throw Error('Partner is not a physical square area');cache.set(m,[a,c]);return [a,c];};
  let anchors=0,pairs=0,squareArea=0,small=0;
  for(const [h,a,l,c]of seeds){if(l>n)continue;anchors++;const m=BigInt('0x'+h),remain=full^m;
    for(const b of index.filter(remain)){pairs++;const [bArea,bc]=areaAndCount(b),count=n-c-bc;if(count<1||count>cap)continue;
      small++;const d=total-a*a-bArea,side=Math.sqrt(d);if(!Number.isInteger(side))continue;
      const r=remain^b,largest=r.toString(2).length;if(side<largest+1)continue;
      squareArea++;const key=r.toString(16);if(!results.has(key))results.set(key,[key,side,count,h,b.toString(16)]);
    }
  }
  return {n,anchors,pairs,small,squareArea,candidates:[...results.values()].sort((a,b)=>a[2]-b[2]||a[1]-b[1]||a[0].localeCompare(b[0]))};
}
