// Read the catalog produced by node windmill_holes.mjs 55000000 --geometry.
// Generate two-bottom-block instances with an occupied-label count in an inclusive
// interval (29..51 by default). Rows are inputs for two_bottom_blocks.cpp.
// Reflect vertically to make the left span no greater than the right span; when
// equal, use the unordered pair of root IDs. For each pair, disjoint label masks
// and a per-cardinality area subset test use the established 126-board lower bound.
import {readFileSync} from 'node:fs';
function bottomInstances(catalog, minimum, maximum) {
  const byWidth=Array.from({length:177},()=>[]);
  const row=[];
  for(let i=0;i<catalog.length;i++){
    const [hex,w,h]=catalog[i], mask=BigInt('0x'+hex);
    let count=0;for(let b=mask;b;b&=b-1n)count++;
    if(w<176)byWidth[w].push([i,mask,h,count]);
    if(w!==h&&h<176)byWidth[h].push([i,mask,w,count]);
  }
  const seen=new Set(),anchors=[];
  for(let b=1;b<=88;b++){
    for(const [i,m,h,c1] of byWidth[b])for(const [j,n,t,c2] of byWidth[176-b]){
      const count=c1+c2;
      if(count<minimum||count>maximum||(b===88&&i>=j)||(m&n))continue;
      const z=m|n,hex=z.toString(16);
      const key=[hex,...(b===88&&h>t?[t,h,b]:[h,t,b])].join('_');
      if(seen.has(key))continue;
      seen.add(key);anchors.push([i,j,b,h,t,hex,51-count]);
    }
  }
  anchors.sort((a,b)=>a[6]-b[6]);
  const jobs=[];
  for(let id=0;id<anchors.length;id++){
    const [i,j,b,h,t,hex,n]=anchors[id], mask=BigInt('0x'+hex);
    const required=(176*176-b*h-(176-b)*t)/2;
    if(required<0||!Number.isInteger(required))continue;
    const pool=Array.from({length:51},(_,i)=>i+1).filter(k=>!(mask&(1n<<BigInt(k-1))));
    const cap=pool.length-12;if(cap<0)continue;
    const possible=Array(cap+1).fill(0n);possible[0]=1n;let fit=0;
    for(const k of pool){
      const usable=[0,1].some(o=>{const w=k+o,y=k+1-o;
        return (w<=b&&y<=176-h)||(w<=176-b&&y<=176-t)||(w<=176&&y<=176-Math.max(h,t));});
      if(!usable)continue;
      fit++;
      for(let c=Math.min(cap,fit);c>=1;c--)possible[c]|=possible[c-1]<<BigInt(k*(k+1)/2);
    }
    if(!possible.some(v=>(v&(1n<<BigInt(required)))!==0n))continue;
    jobs.push([id,176,176,126,126,n,25000000,b,h,t,...pool]);
  }
  return {anchors,jobs};
}
const [file,minimum='29',maximum='51']=process.argv.slice(2);
if(!file)throw Error('expected catalog JSON path');
const {catalog}=JSON.parse(readFileSync(file,'utf8'));
const {anchors,jobs}=bottomInstances(catalog,Number(minimum),Number(maximum));
console.error(JSON.stringify({uniqueAnchorGeometries:anchors.length,areaCompatible:jobs.length}));
for(const row of jobs)console.log(row.join(' '));
