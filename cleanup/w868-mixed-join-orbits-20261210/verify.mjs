// Run: node verify.mjs /path/to/NineCatalogueData.lean
// Read pinned source bytes from git show 725c9cff74c10c3a22d70677e185a0e02febcf28:research/math-fleet/workers/w868/experiments/NineCatalogueData.lean.
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
function analyse(source) {
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
  function unpack(n,count,bits){const match=source.match(new RegExp(`def numbers${n} : Array Nat := #\\[([^\\]]+)\\]`));assert(match,"missing array");const a=match[1].split(",").map(x=>BigInt(x.trim()));assert(a.length===Math.ceil(count/16),"packed size");const xs=Array.from({length:count},(_,i)=>Number((a[i>>4]>>BigInt(bits*(i%16)))&((1n<<BigInt(bits))-1n)));assert(new Set(xs).size===count,"duplicate exact masks");return xs}
  function one(E,n){
    const adj=Array(n).fill(0),deg=Array(n).fill(0);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(E&(1<<(j*(j-1)/2+i))){adj[i]|=1<<j;adj[j]|=1<<i}
    for(let i=0;i<n;i++)deg[i]=pop(adj[i]);
    const sig=adj.map((a,i)=>[deg[i],...Array.from({length:n},(_,j)=>a&(1<<j)?deg[j]:-1).sort((a,b)=>a-b)].join(","));
    const candidates=sig.map(s=>sig.flatMap((t,j)=>s===t?[j]:[]));
    const order=Array.from({length:n},(_,i)=>i).sort((i,j)=>candidates[i].length-candidates[j].length||deg[j]-deg[i]);
    const p=Array(n).fill(-1), autos=[];
    function dfs(d,used){if(d===n){autos.push(p.slice());return}const i=order[d];for(const j of candidates[i]){if(used&(1<<j))continue;let ok=true;for(let a=0;a<d;a++){const v=order[a];if(!!(adj[i]&(1<<v))!==!!(adj[j]&(1<<p[v]))){ok=false;break}}if(ok){p[i]=j;dfs(d+1,used|(1<<j));p[i]=-1}}}
    dfs(0,0);const size=1<<n, visited=new Uint8Array(size), rep=[];
    let fixed=0;for(const a of autos){let seen=0,c=0;for(let i=0;i<n;i++)if(!(seen&(1<<i))){c++;let j=i;do{seen|=1<<j;j=a[j]}while(j!==i)}fixed+=1<<c}
    assert(fixed%autos.length===0,"Burnside integral");
    for(let m=0;m<size;m++)if(!visited[m]){rep.push(m);for(const a of autos){let b=0;for(let i=0;i<n;i++)if(m&(1<<i))b|=1<<a[i];visited[b]=1}}
    assert(rep.length===fixed/autos.length,"orbit mismatch");
    const triangles=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(adj[i]&(1<<j))for(let k=j+1;k<n;k++)if((adj[i]&adj[j])&(1<<k)){triangles.push((1<<i)|(1<<j)|(1<<k));assert(!(adj[i]&adj[j]&adj[k]),"parent contains K4")}
    const legal=new Uint8Array(size);for(let m=0;m<size;m++)legal[m]=+!triangles.some(t=>(m&t)===t);
    const three=new Uint8Array(size);const classes=[0,0,0];let colourings=0;
    function color(i,used){if(i===n){colourings++;for(const c of classes){let complement=(size-1)^c;for(let m=complement;;m=(m-1)&complement){three[m]=1;if(!m)break}}return}
      for(let c=0;c<Math.min(3,used+1);c++)if(!(classes[c]&adj[i])){classes[c]|=1<<i;color(i+1,Math.max(used,c+1));classes[c]^=1<<i}}
    color(0,0);
    let legalMasks=0,threeMasks=0,legalOrbits=0,threeOrbits=0;
    for(let m=0;m<size;m++){legalMasks+=legal[m];threeMasks+=three[m];assert(!three[m]||legal[m],"3col extension contains K4")}
    for(const m of rep){legalOrbits+=legal[m];threeOrbits+=three[m]}
    // Independent restricted Burnside counts and direct orbit invariance.
    let fixedLegal=0,fixedThree=0;
    for(const a of autos){
      let seen=0;const cycles=[];
      for(let i=0;i<n;i++)if(!(seen&(1<<i))){let cyc=0,j=i;do{cyc|=1<<j;j=a[j]}while(j!==i);cycles.push(cyc);seen|=cyc}
      for(let t=0;t<(1<<cycles.length);t++){let m=0;for(let j=0;j<cycles.length;j++)if(t&(1<<j))m|=cycles[j];fixedLegal+=legal[m];fixedThree+=three[m]}
    }
    assert(fixedLegal===legalOrbits*autos.length&&fixedThree===threeOrbits*autos.length,"restricted Burnside mismatch");
    // Independent exact 3-colouring solver on the actual extension,
    // starting with colour 0 at the new vertex; no parent partitions reused.
    const aa=[...adj,0],cc=Array(n+1).fill(-1);
    function isThree(m){
      for(let i=0;i<n;i++)aa[i]=adj[i]|((m&(1<<i))?(1<<n):0);
      aa[n]=m;cc.fill(-1);cc[n]=0;
      function search(left){if(!left)return true;let best=-1,bestMask=0,bestCount=4,bestDegree=-1;
        for(let i=0;i<n;i++)if(cc[i]<0){let forbidden=0;for(let j=0;j<=n;j++)if(cc[j]>=0&&(aa[i]&(1<<j)))forbidden|=1<<cc[j];let avail=7^forbidden,count=pop(avail),degree=pop(aa[i]);if(!count)return false;if(count<bestCount||(count===bestCount&&degree>bestDegree)){best=i;bestMask=avail;bestCount=count;bestDegree=degree}}
        for(let c=0;c<3;c++)if(bestMask&(1<<c)){cc[best]=c;if(search(left-1)){cc[best]=-1;return true}cc[best]=-1}return false}
      return search(n);
    }
    for(const m of rep){
      assert(+isThree(m)===three[m],"independent direct colouring mismatch");
      for(const a of autos){let b=0;for(let i=0;i<n;i++)if(m&(1<<i))b|=1<<a[i];assert(legal[m]===legal[b]&&three[m]===three[b],"noninvariant terminal")}
    }
    let maximalThree=0;for(let m=0;m<size;m++)if(three[m]){let maximal=true;for(let i=0;i<n;i++)if(!(m&(1<<i))&&three[m|(1<<i)]){maximal=false;break}maximalThree+=+maximal}
    return [autos.length,rep.length,legalMasks,threeMasks,legalOrbits,threeOrbits,colourings,maximalThree];
  }
  const out={};for(const [n,count,bits] of [[7,685,21],[8,6431,28]]){const xs=unpack(n,count,bits);const totals=[0,0,0,0,0,0,0,0];let hash=14695981039346656037n, nontrivial=0;for(const E of xs){const row=one(E,n);row.forEach((v,i)=>totals[i]+=v);nontrivial+=+(row[0]>1);for(const v of [E,...row.slice(0,7)])hash=((hash^BigInt(v))*1099511628211n)&((1n<<64n)-1n)}out[n]={parents:count,allMasks:count*(1<<n),automorphismCount:totals[0],orbits:totals[1],legalMasks:totals[2],threeMasks:totals[3],legalOrbits:totals[4],threeOrbits:totals[5],properParentPartitions:totals[6],maximalThreeMasks:totals[7],nontrivialParents:nontrivial,nonterminalOrbits:totals[4]-(n===8?totals[5]:0),fnv64:hash.toString(16).padStart(16,"0")}}
  return out;
}
const source=readFileSync(process.argv[2]);
const sha=createHash('sha256').update(source).digest('hex');
if(sha!=='7293cfe2d5eee26f7fa1d958097de5460f2c336dc2b02d4b30686699aae9192c')throw Error('Wrong exact Lean table bytes: '+sha);
const result=analyse(source.toString('utf8'));
const expected={"7":{"parents":685,"allMasks":87680,"automorphismCount":10750,"orbits":53678,"legalMasks":69312,"threeMasks":65379,"legalOrbits":41616,"threeOrbits":39067,"properParentPartitions":8032,"maximalThreeMasks":2247,"nontrivialParents":567,"nonterminalOrbits":41616,"fnv64":"b334f4c78758e8ab"},"8":{"parents":6431,"allMasks":1646336,"automorphismCount":82555,"orbits":1175324,"legalMasks":1180897,"threeMasks":1024274,"legalOrbits":831359,"threeOrbits":711401,"properParentPartitions":65153,"maximalThreeMasks":23024,"nontrivialParents":4296,"nonterminalOrbits":119958,"fnv64":"4028b63021fd935e"}};
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error('Regression totals changed');
console.log(JSON.stringify({sha,result},null,2));
