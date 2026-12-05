import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function replay(rows,tree) {
  const need=(x,label)=>{if(!x)throw Error(label)};
  const source=[0,2,4,5,6,7,8,9,10],V=source.map((_,i)=>i),N=[4,0,2,7],P=[3,8],Q=[5,6],HUB=1;
  const pairs=V.flatMap(i=>V.filter(j=>i<j&&(rows[source[i]]>>source[j]&1)).map(j=>[i,j]));
  need(pairs.length===14,'original induced edges');
  const ordered=(x,y)=>pairs.reduce((s,[i,j])=>s+x[i]*y[j]+x[j]*y[i],0n);
  const gcd=(a,b)=>b?gcd(b,a%b):a, D=v=>v[0]+4n*v[1]+2n*v[2]+4n*v[3];
  function midpoint(v,u){
    const a=D(v),b=D(u),t=v.map((z,i)=>z*b+u[i]*a),g=t.reduce(gcd,0n);
    return t.map(n=>n/g);
  }
  const h=[1n,0n,0n,0n],a=[0n,1n,0n,0n],u=[0n,0n,1n,0n],v=[0n,0n,0n,1n],balance=[2n,1n,2n,0n];
  const map=new Map(tree.map(row=>[row.path,row]));
  need(map.size===tree.length,'duplicate original paths');
  const read=new Set(),vertices=new Set(),denominators=[],witnesses=[];
  const stats={splits:0,leaves:0,originalBoxEntries:0,exactHalfMasses:0,orderedControls:0,strictNoncentralDiagonals:0,centralEqualityDiagonals:0,maxDepth:0};
  function walk(vs,path) {
    const n=map.get(path);need(n&&!read.has(path),'missing or repeated physical path '+path);read.add(path);
    stats.maxDepth=Math.max(stats.maxDepth,path.length-1);
    if(n.bisect){
      const [i,j]=n.bisect;need(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&i<j&&j<=3&&!n.x,'original split');
      const m=midpoint(vs[i],vs[j]);stats.splits++;
      for(const [k,bit] of [[i,'0'],[j,'1']]){const lifted=vs.slice();lifted[k]=m;walk(lifted,path+bit)}
      return;
    }
    need(n.x.length===4,'four original selectors');
    const xs=n.x.map(row=>{need(row.length===9&&row.every(z=>Number.isSafeInteger(z)&&z>=0),'original selector literal');return row.map(x=>BigInt(x))});
    for(let i=0;i<4;i++){
      const [H,A,U,B]=vs[i],den=D(vs[i]),w=V.map(j=>j===HUB?H:N.includes(j)?A:P.includes(j)?U+B:B);
      need(w.reduce((s,t)=>s+t,0n)===den&&den>0n,'true weighted capacity');
      need(xs[i].every((z,j)=>z>=0n&&z<=2n*w[j])&&xs[i].reduce((s,t)=>s+t,0n)===den,'original box or half mass');
      vertices.add(vs[i].join());denominators.push(den);
      stats.originalBoxEntries+=9;stats.exactHalfMasses++;
      for(let j=0;j<4;j++){
        const cost=25n*ordered(xs[i],xs[j]),bound=4n*den*D(vs[j]);need(cost<=bound,'original mixed control');stats.orderedControls++;
        if(i===j){
          const only=H===2n*A&&U===2n*A&&B===0n;
          need(cost<bound||only,'noncentral equality');if(cost===bound)stats.centralEqualityDiagonals++;else stats.strictNoncentralDiagonals++;
        }
      }
    }
    witnesses.push({vs,xs});stats.leaves++;
  }
  walk([balance,h,a,v],'0');walk([balance,a,u,v],'1');walk([balance,u,h,v],'2');
  need(read.size===map.size&&stats.leaves===stats.splits+3,'complete cone decomposition');

  // Physical redistribution into arbitrary unequal T pairs. All calculations use a common integer unit.
  function concentrate(x,pair,weights) {
    const [i,j]=pair,total=x[i]+x[j],big=weights[i]>=weights[j]?i:j,small=i===big?j:i;
    const z=total<weights[big]?total:weights[big];
    x[big]=z;x[small]=total-z;
    need(x[small]>=0n&&x[small]<=weights[small],'remaining pair mass');
  }
  let redistributed=0,withStrictImprovement=0;
  const bary=[1n,2n,3n,5n];
  for(const {vs,xs} of witnesses){
    const M=vs.reduce((k,z)=>k*D(z),1n),factors=vs.map((v,i)=>bary[i]*(M/D(v)));
    const mix=V.map(j=>factors.reduce((s,k,i)=>s+k*xs[i][j],0n));
    const caps=V.map(j=>2n*vs.reduce((s,z,i)=>{
      const b=j===HUB?z[0]:N.includes(j)?z[1]:P.includes(j)?z[2]+z[3]:z[3];return s+factors[i]*b;
    },0n));
    const den=2n*M*bary.reduce((s,v)=>s+v,0n);
    need(mix.reduce((s,v)=>s+v,0n)*2n===den&&caps.reduce((s,v)=>s+v,0n)===den,'sampled triangle mixture');
    const srcCost=ordered(mix,mix);
    for(const [k,l] of [[0,0],[1,3],[3,1],[4,2],[2,4]]) {
      // Multiply all input units by four to split each pair in exact quarters.
      const old=mix.map(t=>4n*t), capacity=caps.map(t=>4n*t), Tcap=capacity.slice();
      Tcap[P[0]]=2n*caps[P[0]]*BigInt(k);Tcap[P[1]]=2n*caps[P[0]]*BigInt(4-k);
      Tcap[Q[0]]=2n*caps[Q[0]]*BigInt(l);Tcap[Q[1]]=2n*caps[Q[0]]*BigInt(4-l);
      const z=old.slice();concentrate(z,P,Tcap);concentrate(z,Q,Tcap);
      const best=[0,1,2,3].map(flip=>{
        const y=z.slice();for(let j=0;j<4;j++)y[N[j]]=old[N[j^flip]];
        need(y.every((v,i)=>v>=0n&&v<=Tcap[i])&&y.reduce((s,v)=>s+v,0n)*2n===4n*den,'rearranged original feasibility');return ordered(y,y);
      }).reduce((a,b)=>a<b?a:b);
      need(best<=16n*srcCost&&25n*best<(4n*den)**2n,'strict positive off-center original interpolation');
      if(best<16n*srcCost)withStrictImprovement++;
      redistributed++;
    }
  }
  return {nodes:read.size,uniqueRationalVertices:vertices.size,maximumDenominator:String(denominators.reduce((a,b)=>a>b?a:b)),...stats,
    independentlyRedistributedOriginalHalves:redistributed,strictRedistributionImprovements:withStrictImprovement};
}
const get=n=>readFileSync(new URL(n,import.meta.url),'utf8'),sha=t=>createHash('sha256').update(t).digest('hex');
const guard=get('../../../c00-sharpness/C00PrimitiveGuard.lean'),source=get('nine-pair-mean-tree.json');
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')throw Error('original graph hash');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('index');return +m[2]});
console.log(JSON.stringify({originalGraphSHA256:sha(guard),treeSHA256:sha(source),...replay(rows,JSON.parse(source))},null,2));